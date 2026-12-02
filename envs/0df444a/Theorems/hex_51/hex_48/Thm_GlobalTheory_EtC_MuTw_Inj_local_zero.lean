-- Prove2me | Theorems.hex_51.hex_48.Thm_GlobalTheory_EtC_MuTw_Inj_local_zero
-- name    : GlobalTheory.EtC.MuTw.Inj.local_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T14:06:19.95234+00:00
-- url     : https://prove2.me/theorems/51480830-9195-502c-9117-ce05e3349ba6
-- title:
--   Inj: local zero
-- statement:
--   The Inj construction uses the local zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsInjective.lean#L58-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsInjective.lean#L58-L107

import Mathlib
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_aa.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCoverStatement
import Definitions.hex_64.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorSectionsLocallyBijectiveStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_9b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdPropertiesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_f5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.MuTw
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw GlobalTheory.EtC.MuTw.Inj
variable (q : ℕ) [NeZero q]

theorem GlobalTheory.EtC.MuTw.Inj.local_zero (V : Scheme.{0}) [IsAffine V] (m : (twF q 1).obj Γ(V, ⊤))
    (hm : ((eta q).app Γ(V, ⊤)).hom m = 0) (v : V) :
    ∃ (W : Scheme.{0}) (k : W ⟶ V), IsAffine W ∧ Etale k ∧ v ∈ Set.range k ∧ ((twF q 1).map k.appTop).hom m = 0 := by sorry
