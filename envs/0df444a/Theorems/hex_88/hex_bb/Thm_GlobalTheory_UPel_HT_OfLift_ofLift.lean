-- Prove2me | Theorems.hex_88.hex_bb.Thm_GlobalTheory_UPel_HT_OfLift_ofLift
-- name    : GlobalTheory.UPel.HT.OfLift.ofLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:11:08.116678+00:00
-- url     : https://prove2.me/theorems/88bbb91c-d821-5c7e-8764-46c956ff9eb0
-- title:
--   Of Lift: of Lift
-- statement:
--   The Of Lift construction uses the of Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePointOfLevelLiftHarrisTaylor.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePointOfLevelLiftHarrisTaylor.lean#L39-L53

import Mathlib
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_48.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackComp
import Definitions.hex_de.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectOfLevelLiftStatement
import Definitions.hex_04.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPullbackAbelianMapUniqueOfBaseEqStatement
import Definitions.hex_46.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePointOfLevelLiftHarrisTaylor
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.OfLift

theorem GlobalTheory.UPel.HT.OfLift.ofLift : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N N' : ℕ), 3 ≤ N → ∀ (hd : N ∣ N') (hc : N'.Coprime p) (M : Model b N) (M' : Model b N') (π : M'.X ⟶ M.X), π ≫ M.s = M'.s → ∀ (om : ObjMap (M'.univ.forget N hd hc) M.univ π) (T : Over M.X) (lv : D.La → (T ⟶ M.univ.A)), IsLift M.univ N' T lv → ∃ g : T.left ⟶ M'.X, g ≫ π = T.hom ∧ ∀ a, (lv a).left = g ≫ (M'.univ.eta a).left ≫ om.φ := by sorry
