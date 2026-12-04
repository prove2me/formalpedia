-- Prove2me | Theorems.hex_a7.hex_ee.Thm_GlobalTheory_T_almostLowerTriangular_diag_minor_isUnit
-- name    : GlobalTheory.T.almostLowerTriangular_diag_minor_isUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:07:39.955611+00:00
-- url     : https://prove2.me/theorems/a7eed0ef-6112-57f7-bcc6-a88178de7b7f
-- title:
--   T: almost Lower Triangular diag minor is Unit
-- statement:
--   The T construction uses the almost Lower Triangular diag minor is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlmostLowerTriangularDiagMinorIsUnitStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlmostLowerTriangularDiagMinorIsUnitStatement.lean#L9-L10

import Mathlib
import Definitions.hex_32.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostLowerTriangularDiagMinorIsUnit
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_7f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostLowerTriangularDiagMinorIsUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.almostLowerTriangular_diag_minor_isUnit : ∀ (ι : Type) (m : ι → ℕ) (τ : ι) (a b : Fin (m τ)), (b : ℕ) = a + 1 → ∀ (K : Type) [Field K] (O : Subring K) (g : Mat m K), AlmostLow τ a b g → Par 0 O g → (∀ x : Root m, x ≠ ⟨τ, a⟩ → x ≠ ⟨τ, b⟩ → g x.1 x.2 x.2 ≠ 0 ∧ (g x.1 x.2 x.2)⁻¹ ∈ O) ∧ minor τ a b g ≠ 0 ∧ (minor τ a b g)⁻¹ ∈ O := by sorry
