-- Prove2me | Theorems.hex_89.hex_f6.Thm_LateralTheory_EtaleFoundations_kt_mono_sh
-- name    : LateralTheory.EtaleFoundations.kt_mono_sh
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:58.778341+00:00
-- url     : https://prove2.me/theorems/89f6cc7e-1c23-5bf9-b598-2133fed5ec24
-- title:
--   Etale Foundations: kt mono sh
-- statement:
--   The Etale Foundations construction uses the kt mono sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe.lean#L6-L12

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

theorem LateralTheory.EtaleFoundations.kt_mono_sh (q : ℕ) (T G : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))) (ι : T ⟶ G)
    (hι : ∀ A, Function.Injective (ι.app A).hom) :
    Mono ((presheafToSheaf Scheme.etaleTopology _).map (Functor.whiskerLeft Scheme.Γ ι)) := by sorry
