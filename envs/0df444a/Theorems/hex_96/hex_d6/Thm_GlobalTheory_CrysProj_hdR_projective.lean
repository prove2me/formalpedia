-- Prove2me | Theorems.hex_96.hex_d6.Thm_GlobalTheory_CrysProj_hdR_projective
-- name    : GlobalTheory.CrysProj.hdR_projective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:36:16.132338+00:00
-- url     : https://prove2.me/theorems/96d6ce91-3319-54eb-bdb4-48fd8fdb602a
-- title:
--   Crys Proj: hd R projective
-- statement:
--   The Crys Proj construction uses the hd R projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstDeRhamHomologyProjectiveOverTensorIntegers.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstDeRhamHomologyProjectiveOverTensorIntegers.lean#L17-L36

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_06.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveCharZeroTensorRingOfIntegersStatement
import Definitions.hex_71.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveReductionOfFlatLiftStatement
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatLiftModPSqPerfectFieldStatement
import Definitions.hex_2c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalFiniteFreeReducesToDeRhamStatement
import Definitions.hex_97.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCohomologyProjectiveModuleStatement
import Definitions.hex_85.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstDeRhamHomologyProjectiveOverTensorIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CrysProj

theorem GlobalTheory.CrysProj.hdR_projective : ∀ (F : Type) [Field F] [NumberField F] (k : Type) [Field k] (A₀ : Over (Sp k)) [GrpObj A₀] [IsCommMonObj A₀], IsAbelianScheme A₀ → ∀ a : OAct (𝓞 F) A₀, letI := tensorModule (dp0 k) (𝟙 _) a; Module.Projective (k ⊗[ℤ] 𝓞 F) (HdR A₀) := by sorry
