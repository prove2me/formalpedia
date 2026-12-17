-- Prove2me | Theorems.hex_c7.hex_93.Thm_FullNonlocality_theorem_4
-- name    : FullNonlocality.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:12.16118+00:00
-- url     : https://prove2.me/theorems/c7937dba-aad2-55b7-933c-d05006183c9a
-- title:
--   Theorem 4 — rank-1 measurements with $\le m_A,m_B$ outcomes have elements with $|\langle\psi|A\otimes B\rangle|\ge(\sqrt{\lambda_0}-\sqrt{\lambda_1}\sqrt{(m_A-1)(m_B-1)})/\sqrt{m_Am_B}$
-- statement:
--   Consider a $d$-dimensional entangled state $|\psi\rangle=\sum_{i=0}^{d-1}\sqrt{\lambda_i}|ii\rangle$ with Schmidt coefficients $\lambda_0\ge\lambda_1\ge\dots\ge\lambda_{d-1}$ ($d\ge2$, entangled: $\lambda_1>0$). Let Alice perform a rank-1 measurement with at most $m_A$ outcomes, $\{|A_l\rangle\langle A_l|\}_{l<k_A}$ with $k_A\le m_A$, nonzero $|A_l\rangle\in\mathbb C^d$ and $\sum_l|A_l\rangle\langle A_l|=\mathbb 1$, and Bob a rank-1 measurement $\{|B_{l'}\rangle\langle B_{l'}|\}_{l'<k_B}$ with $k_B\le m_B$ outcomes of the same kind. Then there exist a POVM element $A=|A_l\rangle\langle A_l|$ for Alice and $B=|B_{l'}\rangle\langle B_{l'}|$ for Bob such that
--   $$|\langle\psi|A\otimes B\rangle|\ge\frac{\sqrt{\lambda_0}-\sqrt{\lambda_1}\sqrt{(m_A-1)(m_B-1)}}{\sqrt{m_Am_B}},\qquad(33)$$
--   where $\langle\psi|A\otimes B\rangle=\sum_{i,j}\overline{\psi_{ij}}\,\langle i|A_l\rangle\langle j|B_{l'}\rangle$.
--
--   Differences from the source:
--   - reading: "d-dimensional entangled state" with λ_0 ≥ λ_1 ≥ ⋯ (λ_1 appears in (33)) → d ≥ 2, λ antitone Schmidt coefficients and 0 < λ_1; reason: sorted Schmidt coefficients give an entangled state iff λ_1 > 0, and λ_1 requires d ≥ 2
--   - encoding: rank-1 measurement with at most m outcomes, elements |A⟩⟨A|, and |⟨ψ|A ⊗ B⟩| → k ≤ m nonzero vectors u_l with ∑_l |u_l⟩⟨u_l| = 1; the modulus of the inner product of ψ with the product vector u_l ⊗ v_{l'}; reason: Lean convention; the paper's ⟨ψ|A ⊗ B⟩ is the inner product of ψ with |A⟩|B⟩ (App. G, Eq. (G4))
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Theorem 4, p. 7

import Mathlib
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

open Matrix

namespace FullNonlocality

/-- Theorem 4 (arXiv:2604.26605v1, Eq. (33), p. 7; restated and proved in App. G, p. 15): let
`|ψ⟩ = ∑_{i<d} √λ_i |ii⟩` be entangled with `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{d−1}`. If Alice and Bob perform
rank-1 measurements `{|u_l⟩⟨u_l|}_{l<kA}` and `{|v_l⟩⟨v_l|}_{l<kB}` with at most `mA`, resp. `mB`
outcomes, then some elements `A = |u_l⟩⟨u_l|`, `B = |v_{l'}⟩⟨v_{l'}|` satisfy
`|⟨ψ|A ⊗ B⟩| ≥ (√λ_0 − √λ_1 √((mA − 1)(mB − 1)))/√(mA mB)`. -/
theorem theorem_4 (d : ℕ) (hd : 2 ≤ d) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (hanti : Antitone lam) (hent : 0 < lam ⟨1, by omega⟩)
    (mA mB kA kB : ℕ) (hkA : kA ≤ mA) (hkB : kB ≤ mB)
    (u : Fin kA → Fin d → ℂ) (v : Fin kB → Fin d → ℂ)
    (hu0 : ∀ l, u l ≠ 0) (hv0 : ∀ l, v l ≠ 0)
    (hu : ∑ l, vecMulVec (u l) (star (u l)) = 1) (hv : ∑ l, vecMulVec (v l) (star (v l)) = 1) :
    ∃ l l', (Real.sqrt (lam ⟨0, by omega⟩) -
          Real.sqrt (lam ⟨1, by omega⟩) * Real.sqrt (((mA : ℝ) - 1) * ((mB : ℝ) - 1))) /
        Real.sqrt ((mA : ℝ) * mB) ≤
      ‖star (schmidtVec lam) ⬝ᵥ (fun ij : Fin d × Fin d => u l ij.1 * v l' ij.2)‖ := by sorry

end FullNonlocality
