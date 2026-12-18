-- Prove2me | Theorems.hex_75.hex_d5.Thm_GlobalTheory_T_firstDeRhamHomology_projective_over_tensor_integers
-- name    : GlobalTheory.T.firstDeRhamHomology_projective_over_tensor_integers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:06:19.92826+00:00
-- url     : https://prove2.me/theorems/75d56643-f5a4-5788-963c-c82eaa0e265e
-- title:
--   T: first De Rham Homology projective over tensor integers
-- statement:
--   The T construction uses the first De Rham Homology projective over tensor integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstDeRhamHomologyProjectiveOverTensorIntegersStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstDeRhamHomologyProjectiveOverTensorIntegersStatement.lean#L9-L10

import Mathlib
import Definitions.hex_85.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstDeRhamHomologyProjectiveOverTensorIntegers
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_94.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstDeRhamHomologyProjectiveOverTensorIntegersStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.firstDeRhamHomology_projective_over_tensor_integers : ∀ (F : Type) [Field F] [NumberField F] (k : Type) [Field k] (A₀ : Over (Sp k)) [GrpObj A₀] [IsCommMonObj A₀], IsAbelianScheme A₀ → ∀ a : OAct (𝓞 F) A₀, letI := tensorModule (dp0 k) (𝟙 _) a; Module.Projective (k ⊗[ℤ] 𝓞 F) (HdR A₀) := by sorry
