-- Prove2me | Theorems.hex_b8.hex_03.Thm_GlobalTheory_ShortBlock_mul_mem_HHa
-- name    : GlobalTheory.ShortBlock.mul_mem_HHa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:53:43.159861+00:00
-- url     : https://prove2.me/theorems/b8036122-7c3a-5b2e-921f-2759e4bb3192
-- title:
--   Short Block: mul mem HHa
-- statement:
--   The Short Block construction uses the mul mem HHa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ShortSeriesBlockProduct.lean#L125-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ShortSeriesBlockProduct.lean#L125-L183

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {T : Type} {r : T → ℕ} {n m : ℕ} {k : Type} [Field k]
variable {n₁ n₂ : ℕ}

theorem GlobalTheory.ShortBlock.mul_mem_HHa (cc : T → T) (isX : T → Prop) {a₁ a₂ : T → ℕ → ℕ}
    {P₁ : MvPolynomial (Letter T r n₁) k} {P₂ : MvPolynomial (Letter T r n₂) k}
    (h₁ : P₁ ∈ HHa r n₁ k cc isX a₁) (h₂ : P₂ ∈ HHa r n₂ k cc isX a₂) :
    rename (col (Fin.castAdd n₂)) P₁ * rename (col (Fin.natAdd n₁)) P₂ ∈
      HHa r (n₁ + n₂) k cc isX (fun τ i => a₁ τ i + a₂ τ i) := by sorry
