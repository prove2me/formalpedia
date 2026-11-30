-- Prove2me | Theorems.hex_5a.hex_64.Thm_GlobalTheory_IndEtaleLocal_flat_of_isIndEtale
-- name    : GlobalTheory.IndEtaleLocal.flat_of_isIndEtale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:24.718166+00:00
-- url     : https://prove2.me/theorems/5a64a51e-620f-4da3-8d1d-f9ce4c0f24a0
-- title:
--   Ind Etale Local: flat of is Ind Etale
-- statement:
--   The Ind Etale Local construction uses the flat of is Ind Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FlatMapMaximalIdealIsSeparable.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FlatMapMaximalIdealIsSeparable.lean#L31-L58

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalUnramifiedOfIsIndEtale
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits IsLocalRing
open GlobalTheory GlobalTheory.IndEtaleLocal

theorem GlobalTheory.IndEtaleLocal.flat_of_isIndEtale {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (h : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap A S)) : Module.Flat A S := by sorry
