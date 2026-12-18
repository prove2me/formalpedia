-- Prove2me | Theorems.hex_b6.hex_29.Thm_OneBitRenyi_proposition_4_3
-- name    : OneBitRenyi.proposition_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:40.842904+00:00
-- url     : https://prove2.me/theorems/b629cf43-57e9-5995-ae28-9b776303007a
-- title:
--   Proposition 4.3 — Bell quotient and exact rank: $\tilde Z_\pi=UB_\pi U^*$, $\operatorname{rank}Z=\operatorname{rank}R_\pi\le|T|$, majorization, $H_p(Z)\le H_p(q)$, $\|Z\|\ge1/K$
-- statement:
--   Let $G$ be a discrete group, $S=S^{-1}\subset G$ a set of $K$ distinct elements, $\pi:G\to O(m)$ a real orthogonal representation, $\Phi_\pi(X)=\frac1K[\mathrm{Tr}(\pi(s)X\pi(t)^*)]_{s,t\in S}$ and $Z=Z_{\Phi_\pi}$. With $D_q$, $R_\pi$, $B_\pi$, $P_S$, $U$, $T$ as defined:
--
--   * $R_\pi$ is a real correlation matrix and $\mathrm{diag}(B_\pi)=q$.
--   * $\tilde Z_\pi=(P_S\otimes P_S)Z(P_S\otimes P_S)^*=UB_\pi U^*$ (29).
--   * $\operatorname{rank}Z=\operatorname{rank}R_\pi\le|T|$, $\ker U^*\subseteq\ker\tilde Z_\pi$ and $\dim\ker U^*=K^2-|T|$ (30).
--   * $q$, padded with $K^2-|T|$ zeros, is majorized by the eigenvalue vector of $Z$.
--   * $H_p(Z)\le H_p(q)$ for every $p\in[0,\infty]$, and $\|Z\|\ge1/K$ (31).
--
--   Differences from the source:
--   - encoding: input dimension $m$ → `0 < m`; reason: the Bell vector (6) and $\mathcal D(\mathbb C^m)$ need $m\ge1$; excludes only the undefined case $m=0$
--   - encoding: $S$ consists of $K$ distinct elements → `S : Finset G`, `S.Nonempty`; reason: excludes only $K=0$, for which $q$ and $1/K$ are undefined
--   - encoding: majorization after zero padding → `Majorized` on multisets: top-$k$ partial sums and equal totals; reason: Lean convention; same instances
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Proposition 4.3, p. 12

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_48.hex_ec.Def_OneBitRenyi_Quotient

open Matrix
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Proposition 4.3** (Bell quotient and exact rank), arXiv:2609.18747v1, p. 12. Let `G` be a
discrete group, `S = S⁻¹ ⊂ G` a set of `K` distinct elements, `π : G → O(m)` a real orthogonal
representation, `Φ_π(X) = (1/K)[Tr(π(s) X π(t)*)]_{s,t ∈ S}` and `Z = Z_{Φ_π}`. With
`D_q = diag(q)`, `(R_π)_{g,h} = (1/m) Tr π(h⁻¹g)`, `B_π = D_q^{1/2} R_π D_q^{1/2}`, `P_S|s⟩ = |s⁻¹⟩`:
`R_π` is a real correlation matrix, `diag(B_π) = q`,
`Z̃_π = (P_S ⊗ P_S) Z (P_S ⊗ P_S)* = U B_π U*` (29);
`rank Z = rank R_π ≤ |T|`, `ker U* ⊆ ker Z̃_π`, `dim ker U* = K² − |T|` (30); `q` padded with
`K² − |T|` zeros is majorized by the eigenvalue vector of `Z`; `H_p(Z) ≤ H_p(q)` for every
`p ∈ [0, ∞]` and `‖Z‖ ≥ 1/K` (31). -/
theorem proposition_4_3 {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) (hS : S.Nonempty)
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) {m : ℕ} (hm : 0 < m) (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ) :
    let W : Γ → Matrix (Fin m) (Fin m) ℝ := fun g => (π g).1
    let Z := Zmat (chanRep S W)
    IsCorrelation (Rmat S W) ∧
    (∀ g, Bmat S W g g = qv S g) ∧
    Ztilde S W = Umat S * cplx (Bmat S W) * (Umat S)ᴴ ∧
    Z.rank = (Rmat S W).rank ∧
    (Rmat S W).rank ≤ (Tset S).card ∧
    (∀ v : S × S → ℂ, (Umat S)ᴴ *ᵥ v = 0 → Ztilde S W *ᵥ v = 0) ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Umat S)ᴴ)) = S.card ^ 2 - (Tset S).card ∧
    Majorized (Finset.univ.val.map (qv S) + Multiset.replicate (S.card ^ 2 - (Tset S).card) 0)
      (spec Z) ∧
    (∀ p : ℝ≥0∞, renyi p Z ≤ renyiProb p (qv S)) ∧
    1 / (S.card : ℝ) ≤ opNorm Z := by sorry

end OneBitRenyi
