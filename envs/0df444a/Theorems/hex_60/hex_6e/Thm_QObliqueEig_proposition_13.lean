-- Prove2me | Theorems.hex_60.hex_6e.Thm_QObliqueEig_proposition_13
-- name    : QObliqueEig.proposition_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:26.588508+00:00
-- url     : https://prove2.me/theorems/606e853e-10b4-5d9f-8217-a453bc1b508a
-- title:
--   Proposition 13 — norm bound for the inverse of the two-sided preconditioned matrix
-- statement:
--   Let $A$ have no eigenvalue on the unit circle, $n\ge1$, $0<t_1,t_2\le1$, $S_m$ (65), $M=\sum_j|j\rangle\langle j|\otimes(I-\omega_n^{-j}A)$ (60), $\mathrm{QFT}|j\rangle=n^{-1/2}\sum_k\omega_n^{jk}|k\rangle$ and $T_i=t_i|0\rangle\langle0|+\sum_{k\ge1}|k\rangle\langle k|$ (84). Then
--   $$\|(T_2^{-1}\otimes I)(\mathrm{QFT}\otimes I)M^{-1}(\mathrm{QFT}^\dagger\otimes I)(T_1^{-1}\otimes I)\|\le\frac{\|S_0\|}{t_1t_2}+\frac{\sqrt{n-1}}{t_1}\max_m\|S_m\|+\frac{\sqrt{n-1}}{t_2}\max_m\|S_m\|+\|M^{-1}\|,$$
--   the maxima over $0\le m\le n-1$.
--
--   Differences from the source:
--   - reading: A has no eigenvalue on the unit circle (standing in Appendices A.2 and B) → hypothesis NoUnitEig A; reason: needed for Π_in (37), the resolvents and S_m to be defined; it is the standing assumption of the sections
--   - encoding: n (number of nodes), max_m → n ≥ 1; max_m as ⨆ over Fin n; reason: S_m and the QFT need n ≥ 1; a supremum over a finite nonempty index set is the maximum
-- source:
--   arXiv:2609.40254v1, Proposition 13, p. 29

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Proposition 13** (Preconditioned norm bound; arXiv:2609.40254v1, p. 29). Let `A` have no
eigenvalue on the unit circle (standing in Appendix B), `n ≥ 1`, `0 < t₁, t₂ ≤ 1`, and `S_m` (65).
With `M = Σ_j |j⟩⟨j| ⊗ (I − ω_n^{−j}A)` (60), `QFT` (p. 25) and `T_i = t_i|0⟩⟨0| + Σ_{k≥1}|k⟩⟨k|` (84),
the inverse (87) of the preconditioned matrix satisfies (88):
`‖(T₂⁻¹⊗I)(QFT⊗I)M⁻¹(QFT†⊗I)(T₁⁻¹⊗I)‖ ≤ ‖S_0‖/(t₁t₂) + (√(n−1)/t₁) max_m ‖S_m‖ + (√(n−1)/t₂) max_m ‖S_m‖ + ‖M⁻¹‖`,
the maxima over `0 ≤ m ≤ n − 1`. -/
theorem proposition_13 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n : ℕ)
    (hn : 0 < n) (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₁' : t₁ ≤ 1) (ht₂ : 0 < t₂) (ht₂' : t₂ ≤ 1) :
    specNorm ((scaleI n N t₂)⁻¹ * qftI n N * (precM A n)⁻¹ * (qftI n N)ᴴ * (scaleI n N t₁)⁻¹) ≤
      specNorm (dftRes A n 0) / (t₁ * t₂) +
        Real.sqrt ((n : ℝ) - 1) / t₁ * (⨆ m : Fin n, specNorm (dftRes A n (m : ℕ))) +
        Real.sqrt ((n : ℝ) - 1) / t₂ * (⨆ m : Fin n, specNorm (dftRes A n (m : ℕ))) +
        specNorm ((precM A n)⁻¹) := by sorry

end QObliqueEig
