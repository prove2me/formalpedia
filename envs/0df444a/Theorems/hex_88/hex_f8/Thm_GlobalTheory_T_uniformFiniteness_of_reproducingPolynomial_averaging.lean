-- Prove2me | Theorems.hex_88.hex_f8.Thm_GlobalTheory_T_uniformFiniteness_of_reproducingPolynomial_averaging
-- name    : GlobalTheory.T.uniformFiniteness_of_reproducingPolynomial_averaging
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:48.431764+00:00
-- url     : https://prove2.me/theorems/88f8361e-fb07-5e74-9772-8a6c6fb2f6c9
-- title:
--   T: uniform Finiteness of reproducing Polynomial averaging
-- statement:
--   The T construction uses the uniform Finiteness of reproducing Polynomial averaging property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformFinitenessOfReproducingPolynomialAveraginStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformFinitenessOfReproducingPolynomialAveraginStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFinitenessOfReproducingPolynomialAveragin
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_9f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFinitenessOfReproducingPolynomialAveraginStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniformFiniteness_of_reproducingPolynomial_averaging : GlobalTheory.PsCo.Pc3.Repro → (∀ (n : ℕ) (ε : Fin n → Bool) (d : ℕ), ∃ A : Set (Fin n → ℝ), A.Finite ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), ReciprocityTheory.ChartRestriction.DS.IsURepOn (ReciprocityTheory.ChartRestriction.DS.UJset ε) σ → ∀ u : H, ∃ S : Submodule ℂ H, FiniteDimensional ℂ S ∧ Formalism.MainNotions.S.IsKStableOn ε σ S ∧ (∀ P : GlobalTheory.PsCo.Pc1.Poly n, P.totalDegree ≤ d → ∫ k : Formalism.REAL.KG ε, GlobalTheory.PsCo.Pc1.ev (Formalism.REAL.toMK k) P • σ (Formalism.REAL.toMK k) u ∂(Formalism.REAL.muK ε) ∈ S) ∧ ∀ (μ : Fin n → ℝ) (s : H), s ∈ S → s ≠ 0 → Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ s → μ ∈ A) → GlobalTheory.PsCo.Pc3.UFin := by sorry
