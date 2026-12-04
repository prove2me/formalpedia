-- Prove2me | Theorems.hex_c8.hex_2a.Thm_Formalism_L2_KerInert_Loc_hasSubst_resFam
-- name    : Formalism.L2.KerInert.Loc.hasSubst_resFam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:10:39.759577+00:00
-- url     : https://prove2.me/theorems/c82abf49-8da3-55da-b790-7a4f99914f44
-- title:
--   Loc: has Subst res Fam
-- statement:
--   The Loc construction uses the has Subst res Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L43-L44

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

theorem Formalism.L2.KerInert.Loc.hasSubst_resFam [Finite ι] (f : κ → ι) : MvPowerSeries.HasSubst (resFam (R := R) f) := by sorry
