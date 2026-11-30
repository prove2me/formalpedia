-- Prove2me | Theorems.hex_83.hex_d1.Thm_GlobalTheory_ZH_exists_mul_isIntegral_chart
-- name    : GlobalTheory.ZH.exists_mul_isIntegral_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:19.958274+00:00
-- url     : https://prove2.me/theorems/83d17769-8f86-5cb4-806c-88a4925e87b0
-- title:
--   ZH: exists mul is Integral chart
-- statement:
--   The ZH construction uses the exists mul is Integral chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMulIsIntegralChart.lean#L14-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMulIsIntegralChart.lean#L14-L51

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_99.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveClosureIsProjOverStatement
import Definitions.hex_c9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsIntegralMulPowOfSubalgebra
import Definitions.hex_fb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNmOfIsClVeronese
import Definitions.hex_e1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulIsIntegralChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH

theorem GlobalTheory.ZH.exists_mul_isIntegral_chart {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {J : Type} (t : J → Ω)
    {i : J} (hi : t i ≠ 0)
    (hfin : Module.Finite (Subfield.closure (Set.range (algebraMap o Ω) ∪ {x | ∃ i j, x = t j / t i})) Ω)
    (x : Ω) : ∃ a ∈ Algebra.adjoin o (Set.range fun j => t j / t i), a ≠ 0 ∧
      IsIntegral (Algebra.adjoin o (Set.range fun j => t j / t i)) (a * x) := by sorry
