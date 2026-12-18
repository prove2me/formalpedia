-- Prove2me | Theorems.hex_af.hex_bb.Thm_RandQLDPCGV_proposition_5_7
-- name    : RandQLDPCGV.proposition_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:39.188269+00:00
-- url     : https://prove2.me/theorems/afbbef7a-6c6f-5bb6-932b-81588be5aeb8
-- title:
--   Proposition 5.7 — bounding low-weight AEL stabilizers (corrected: $s\le n$)
-- statement:
--   Let $q=p^b$, let $G$ be a $\Delta$-regular bipartite multigraph on $[n]\cup[n]$ satisfying the expander mixing inequality with $\lambda$, let $L_{\rm base}\le\mathbb F_p^{2bkn}$ be an isotropic subspace (a stabilizer code over $q^k$), $L_0\le\mathbb F_p^{2b\Delta}$ a $[[\Delta,k]]_q$ code with inner encodings $\varphi_u$, and $\tilde L_{\rm AEL}=\Phi(L_{\rm base})\oplus L_0^{\oplus n}$. Assume $L_0$ is pure: every nonzero $h\in L_0^{\perp_{\rm sym}}$ has $\mathrm{wt}_q(h)\ge\alpha\Delta$, for some $\alpha\in(0,1)$. Fix $0\le\tau<\alpha$, let $\beta(\tau)=\lambda^2\tau/(\alpha-\tau)^2$ and $s=\lfloor\beta(\tau)n\rfloor$, and assume $s\le n$. Then
--   $$A_{\le\tau n}(L_{\rm AEL})\le\binom ns q^{ks}|L_0|^s=\binom ns q^{\Delta s}.$$
--
--   This bound shows the AEL codes are $\eta$-degenerate, which is what the random concatenation needs from its outer code.
--
--   Differences from the source:
--   - correction: no condition on s = ⌊β(τ)n⌋ → hypothesis s ≤ n; reason: if s > n then C(n, s) = 0 while A_{≤τn}(L_AEL) ≥ 1 (the zero vector), so the printed bound fails (e.g. λ = 1, τ = 1/2, α = 3/5, β = 50, s = 50n); the excluded cases are exactly those where the bound is false; the proof of Theorem 5.2 applies it only with β(τ_n) ≤ δ_base < 1, so s ≤ n (Eq. (14), p. 25)
--   - generalization: L_base an [[n, Rn]]_{q^k} CSS code, L_0 a [[∆, k]]_q CSS code, one encoding φ in every coordinate → L_base any isotropic subspace, L_0 any [[∆, k]]_q stabilizer code, encodings φ_u per vertex; reason: the proof uses only isotropy of L_base, L_0^⊥ = L_0 ⊕ W_u and purity; CSS codes with a common encoding are instances
--   - generalization: (n, ∆, λ)-expander (spectral condition) → ∆-regular bipartite multigraph with the mixing inequality for λ; reason: the proof uses Lemma 5.6, which needs only the mixing inequality
--   - encoding: A_{≤τn}(L_AEL) for the folded code → number of f ∈ L̃_AEL with |Supp_V(f)| ≤ τn; reason: folding is injective and the folded weight is |Supp_V(f)|
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Proposition 5.7, p. 23 (PDF 25)

import Mathlib
import Definitions.hex_b2.hex_12.Def_RandQLDPCGV_AEL

namespace RandQLDPCGV

/-- Proposition 5.7 (arXiv:2610.02648v1, p. 23), with the boundary condition `s ≤ n`: let
`L̃_AEL = Φ(L_base) ⊕ L_0^{⊕n}` be the AEL code over a `∆`-regular bipartite graph with the expander
mixing property for `λ`, `q = p^b`, and assume `L_0` is pure: every nonzero `h ∈ L_0^{⊥sym}` has
`wt_q(h) ≥ α∆`, `α ∈ (0,1)`. For `0 ≤ τ < α`, `β(τ) = λ²τ/(α−τ)²` and `s = ⌊β(τ)n⌋ ≤ n`,
`A_{≤τn}(L_AEL) ≤ C(n,s) q^{ks} |L_0|^s = C(n,s) q^{∆s}`. -/
theorem proposition_5_7 {p : ℕ} [Fact p.Prime] {n Δ k b : ℕ} (hb : 1 ≤ b)
    (nbr : Fin n × Fin Δ → Fin n) (hreg : IsRightRegular nbr) (lam : ℝ) (hmix : HasMixing nbr lam)
    (Lbase : Submodule (ZMod p) (QV p (Fin n × (Fin k × Fin b)))) (hbase : IsIsotropic Lbase)
    (L0 : Submodule (ZMod p) (QV p (Fin Δ × Fin b)))
    (φ : Fin n → (QV p (Fin k × Fin b) →ₗ[ZMod p] QV p (Fin Δ × Fin b)))
    (hφ : ∀ u, IsInnerEncoding L0 (φ u))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hpure : ∀ h ∈ sympPerp L0, h ≠ 0 → α * Δ ≤ (wtBlk h : ℝ))
    (τ : ℝ) (hτ : 0 ≤ τ) (hτα : τ < α) (hs : ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ ≤ n) :
    (aelCountLe nbr Lbase L0 φ τ : ℝ) ≤
        ((n.choose ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ : ℕ) : ℝ) *
          ((p : ℝ) ^ b) ^ (k * ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊) *
          (Nat.card L0 : ℝ) ^ ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ ∧
      ((n.choose ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ : ℕ) : ℝ) *
          ((p : ℝ) ^ b) ^ (k * ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊) *
          (Nat.card L0 : ℝ) ^ ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ =
        ((n.choose ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ : ℕ) : ℝ) *
          ((p : ℝ) ^ b) ^ (Δ * ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊) := by sorry

end RandQLDPCGV
