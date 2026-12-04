-- Prove2me | Theorems.hex_4a.hex_b7.Thm_Formalism_L2_KerInert_Loc_cc_resV
-- name    : Formalism.L2.KerInert.Loc.cc_resV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:46.279425+00:00
-- url     : https://prove2.me/theorems/4ab70cd4-1cd2-5c8d-b294-b40f999041f6
-- title:
--   Loc: cc res V
-- statement:
--   The Loc construction uses the cc res V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L122-L125

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_84.hex_3a.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_cc_resV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]

theorem Formalism.L2.KerInert.Loc.cc_resV (f : κ → ι) (a : MvPowerSeries ι R) :
    MvPowerSeries.constantCoeff (resV f a) = MvPowerSeries.constantCoeff a := by sorry
