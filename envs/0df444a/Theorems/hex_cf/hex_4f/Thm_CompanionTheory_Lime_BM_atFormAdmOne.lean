-- Prove2me | Theorems.hex_cf.hex_4f.Thm_CompanionTheory_Lime_BM_atFormAdmOne
-- name    : CompanionTheory.Lime.BM.atFormAdmOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:43:07.297181+00:00
-- url     : https://prove2.me/theorems/cf4fbc9f-eb0e-5110-9070-eb7a118f3c05
-- title:
--   BM: at Form Adm One
-- statement:
--   The BM construction uses the at Form Adm One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/AtFormAdmOne.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/AtFormAdmOne.lean#L17-L19

import Definitions.hex_82.hex_a7.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DDForm
import Definitions.hex_11.hex_5a.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AtFormAdm
import Definitions.hex_48.hex_3c.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingL2
import Definitions.hex_4f.hex_59.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AtFormAdmOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
open Formalism.FourierDecayAlt.P CompanionTheory.D.Upq

theorem CompanionTheory.Lime.BM.atFormAdmOne (hU : UniqGap) : AtFormAdmOne := by sorry
