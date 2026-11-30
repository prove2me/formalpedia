-- Prove2me | Theorems.hex_5f.hex_82.Thm_GlobalTheory_Models_SubModel_model_pre
-- name    : GlobalTheory.Models.SubModel.model_pre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:32:42.768964+00:00
-- url     : https://prove2.me/theorems/5f82c5ce-68ad-4689-a458-d386d9488323
-- title:
--   Sub Model: model pre
-- statement:
--   The Sub Model construction uses the model pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelPreimageOfInjectiveFinDimRepModelHom.lean#L55-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelPreimageOfInjectiveFinDimRepModelHom.lean#L55-L109

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_2c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddleStatement
import Definitions.hex_e6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.SubModel
variable {k G : Type} [Field k] [Group G]

theorem GlobalTheory.Models.SubModel.model_pre : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (A B : Ob k G) (f : (Fin A.m → k) →ₗ[k] (Fin B.m → k)) (N : Lats k n B.m), IsHom A B f → Function.Injective f → M.Model B N → M.Model A (F.pre A B f N) := by sorry
