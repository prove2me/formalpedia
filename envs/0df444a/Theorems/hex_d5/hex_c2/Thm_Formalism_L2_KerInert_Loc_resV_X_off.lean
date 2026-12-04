-- Prove2me | Theorems.hex_d5.hex_c2.Thm_Formalism_L2_KerInert_Loc_resV_X_off
-- name    : Formalism.L2.KerInert.Loc.resV_X_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:08:05.856426+00:00
-- url     : https://prove2.me/theorems/d5c2fba7-5968-58af-8fb4-fa0e0a611aeb
-- title:
--   Loc: res V X off
-- statement:
--   The Loc construction uses the res V X off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L145-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L145-L156

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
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

theorem Formalism.L2.KerInert.Loc.resV_X_off [Finite ι] {f : κ → ι} (hf : Function.Injective f) (i : ι) (hi : ∀ k, f k ≠ i) :
    resV f (MvPowerSeries.X i : MvPowerSeries ι R) = 0 := by sorry
