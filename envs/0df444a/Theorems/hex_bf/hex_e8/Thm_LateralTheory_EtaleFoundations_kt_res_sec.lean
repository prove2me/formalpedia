-- Prove2me | Theorems.hex_bf.hex_e8.Thm_LateralTheory_EtaleFoundations_kt_res_sec
-- name    : LateralTheory.EtaleFoundations.kt_res_sec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:57.640114+00:00
-- url     : https://prove2.me/theorems/bfe87200-69bd-5449-858d-df379ecf92ae
-- title:
--   Etale Foundations: kt res sec
-- statement:
--   The Etale Foundations construction uses the kt res sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe.lean#L14-L20

import Definitions.hex_97.hex_90.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotien
import Definitions.hex_9f.hex_75.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.kt_res_sec (q : ℕ) (G : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))) (V U : Scheme.{0}) (g : V ⟶ U)
    (x : G.obj Γ(U, ⊤)) :
    Sec.res g (ofRings.sec G U x) = ofRings.sec G V ((G.map g.appTop).hom x) := by sorry
