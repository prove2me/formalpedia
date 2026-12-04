-- Prove2me | Theorems.hex_bf.hex_7d.Thm_Formalism_L2_KerInert_Loc_resV_X
-- name    : Formalism.L2.KerInert.Loc.resV_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:08:11.342576+00:00
-- url     : https://prove2.me/theorems/bf7d29b2-3f37-50f1-b0e8-bde2932dd1a1
-- title:
--   Loc: res V X
-- statement:
--   The Loc construction uses the res V X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L132-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L132-L143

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

theorem Formalism.L2.KerInert.Loc.resV_X [Finite ι] {f : κ → ι} (hf : Function.Injective f) (k : κ) :
    resV f (MvPowerSeries.X (f k) : MvPowerSeries ι R) = MvPowerSeries.X k := by sorry
