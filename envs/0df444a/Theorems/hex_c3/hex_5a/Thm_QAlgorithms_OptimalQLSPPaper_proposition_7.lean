-- Prove2me | Theorems.hex_c3.hex_5a.Thm_QAlgorithms_OptimalQLSPPaper_proposition_7
-- name    : QAlgorithms.OptimalQLSPPaper.proposition_7
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T22:47:07.350657+00:00
-- url     : https://prove2.me/theorems/c35a2d66-76eb-5b1a-82bd-dabb66b1bf55
-- title:
--   Proposition 7 — the enlarged system $L$
-- statement:
--   Let $A$ be an invertible Hermitian $N\times N$ matrix with $\|A\|\le1$, $\|A^{-1}\|\le\kappa$, and $\nu$ a $d$-sparse row-location function for $A$. Then $T^\dagger T=\mathbb 1$, $F^\dagger F\preceq\mathbb 1$, $F^\dagger T=A/\sqrt d$, $L$ has the explicit right inverse of Eq. (23), and $\|L\|\,\|L^{-1}\|\le C\kappa\sqrt d$ for an absolute constant $C$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Prop. 7 and Eqs. (13)–(14), (23), §2.2.
--
--   The matrix $L$ has the signs in Eq. (22). The contraction bound follows from Eq. (13): $F^\dagger F\preceq\|A\|^2 I\preceq\|A\| I\preceq I$ because $\|A\|\le1$.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_02.hex_8f.Def_QAlgorithms_OptimalQLSPPaper_EnlargedSystem

open scoped Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

theorem proposition_7 :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ), 0 < N → 1 ≤ d →
      ∀ (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) (kappa : ℝ),
        A.IsHermitian → IsUnit A → IsLocationFunction A ν →
        specNorm A ≤ 1 → specNorm A⁻¹ ≤ kappa →
        (enlT ν)ᴴ * enlT ν = 1 ∧
        (1 - (enlF A ν)ᴴ * enlF A ν).PosSemidef ∧
        (enlF A ν)ᴴ * enlT ν = ((Real.sqrt d : ℂ))⁻¹ • A ∧
        enlL A ν * Matrix.fromBlocks
            ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)))
            ((Real.sqrt d : ℂ) • (enlT ν * A⁻¹))
            (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ)))
            ((Real.sqrt d : ℂ) • A⁻¹) = 1 ∧
        specNorm (enlL A ν) * specNorm (enlL A ν)⁻¹ ≤ C * kappa * Real.sqrt d := by
  sorry

end QAlgorithms.OptimalQLSPPaper
