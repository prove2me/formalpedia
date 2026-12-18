-- Prove2me | Theorems.hex_c9.hex_d4.Thm_ConstructiveMOE_lemma_3_2
-- name    : ConstructiveMOE.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:31.412102+00:00
-- url     : https://prove2.me/theorems/c9d48ccf-15b6-5945-8c1f-6753574bea55
-- title:
--   Lemma 3.2 — $F$ is real symmetric, $0<F\le1$, $\tau_d(F^2)\ge1-2(2\eta+1)^r(3/L)^{2m}$ and $\|FT_{A_q}F\|\le L$
-- statement:
--   Section 3 parameters: $k=2^s$ ($s\ge1$), an integer $m\ge1$, $r=k(k-1)$, an integer $\eta>\sqrt r$ and a constant $L>3$. The damping term $F=(I+R)^{-1}$ of (3.13) is real symmetric and satisfies $0<F\le1$ and the trace bound (3.15),
--   $$\tau_d(F^2)=\tau_d((I+R)^{-2})\ge1-2\tau_d(R)\ge1-2(2\eta+1)^r(3/L)^{2m}.$$
--   Additionally, for every $A_q$ in the net (3.10), $\|FT_{A_q}F\|\le L$ (3.16).
--
--   Differences from the source:
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{q\in\{-\eta,\dots,\eta\}^r\setminus\{0\}}(T_{A_q}/L)^{2m}$ (3.13) → the sum runs over the integer coordinate vectors $q$ (two $q$ with the same net point $A_q$ each contribute), as printed; reason: follows the display (3.13) literally; the trace bound (3.14) counts $(2\eta+1)^r$ terms, which matches a sum over $q$
--   - encoding: $F$ real symmetric; $0<F\le1$ → every entry of $F$ has zero imaginary part and $F^T=F$; $F$ positive definite and $I-F$ positive semidefinite; reason: Lean convention; same property
--   - encoding: the real numbers $\tau_d(F^2)$, $\tau_d(R)$ → real parts of the complex normalized traces; reason: $F^2$ and $R$ are hermitian, so the traces are real
--   - reading: "the trace bound (3.15)", cited by number → both inequalities of the display (3.15); reason: (3.15) on p. 8 is the chain $\tau_d(F^2)\ge1-2\tau_d(R)\ge1-2(2\eta+1)^r(3/L)^{2m}$
--   - encoding: $A_q$ in the net (3.10) → $A_q$ for every integer vector $q\in\{-\eta,\dots,\eta\}^r\setminus\{0\}$; reason: the net is the set of these $A_q$
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Lemma 3.2, p. 8

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping

open Matrix
open scoped ComplexOrder

namespace ConstructiveMOE

/-- **Lemma 3.2** (F properties), Shou–Gorshkov, arXiv:2609.23946v2, p. 8. Section 3 parameters:
`k = 2^s` (`s ≥ 1`), an integer `m ≥ 1`, `r = k(k − 1)`, an integer `η > √r` and a constant `L > 3`.
The damping term `F = (I + R)^{−1}` of (3.13) is real symmetric, satisfies `0 < F ≤ 1` and the
trace bound (3.15), `τ_d(F²) = τ_d((I + R)^{−2}) ≥ 1 − 2τ_d(R) ≥ 1 − 2(2η + 1)^r (3/L)^{2m}`, and
`‖F T_{A_q} F‖ ≤ L` (3.16) for every net point `A_q`, `q ∈ {−η, …, η}^r \ {0}`. -/
theorem lemma_3_2 (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s) (hm : 1 ≤ m)
    (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L) :
    ((∀ g h, (Fdamp k m η L g h).im = 0) ∧ (Fdamp k m η L)ᵀ = Fdamp k m η L) ∧
    ((Fdamp k m η L).PosDef ∧ (1 - Fdamp k m η L).PosSemidef) ∧
    (1 - 2 * (ntr (Rdamp k m η L)).re ≤ (ntr (Fdamp k m η L * Fdamp k m η L)).re ∧
      1 - 2 * (2 * (η : ℝ) + 1) ^ (k * (k - 1)) * (3 / L) ^ (2 * m) ≤
        (ntr (Fdamp k m η L * Fdamp k m η L)).re) ∧
    ∀ q ∈ qBox (Fin k) η, opNorm (Fdamp k m η L * TA k m (Aq q) * Fdamp k m η L) ≤ L := by sorry

end ConstructiveMOE
