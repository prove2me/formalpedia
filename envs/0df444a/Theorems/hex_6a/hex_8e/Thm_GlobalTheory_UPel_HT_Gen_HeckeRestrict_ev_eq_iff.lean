-- Prove2me | Theorems.hex_6a.hex_8e.Thm_GlobalTheory_UPel_HT_Gen_HeckeRestrict_ev_eq_iff
-- name    : GlobalTheory.UPel.HT.Gen.HeckeRestrict.ev_eq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:41:20.698579+00:00
-- url     : https://prove2.me/theorems/6a8e5e2f-3565-5c76-a1e7-1f2a5938ac5a
-- title:
--   Hecke Restrict: ev eq iff
-- statement:
--   The Hecke Restrict construction uses the ev eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericHeckeMap.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericHeckeMap.lean#L36-L38

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeHeckeTranslateGeometric
import Definitions.hex_41.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingHeckeTranslateEqZeta
import Definitions.hex_ae.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilCommutatorPairingTorsionGeometricPoint
import Definitions.hex_70.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateSimilitudePrimeToPPullbackSquare
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_48.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackComp
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_a7.hex_9d.Thm_GlobalTheory_TorsionGenus_ev_eq_iff
import Theorems.hex_d0.hex_d2.Thm_GlobalTheory_UPel_HT_Hecke_TateTransl_ev_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.HeckeRestrict
variable {G : GDatum} {κ : Type} [Field κ] {Q : Type} [Group Q] {act : G.O → Q → Q}
  {e : ℕ → Q → Q → κˣ → Prop} (I : GTateIso G κ Q act e)

theorem GlobalTheory.UPel.HT.Gen.HeckeRestrict.ev_eq_iff (n : ℕ) (hn : 0 < n) (w w' : G.La) :
    I.ev n w = I.ev n w' ↔ ∃ y, w - w' = n • y := by sorry
