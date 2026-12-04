-- Prove2me | Theorems.hex_8d.hex_16.Thm_Formalism_L2_KerInert_Loc_resV_expS
-- name    : Formalism.L2.KerInert.Loc.resV_expS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:08:57.783569+00:00
-- url     : https://prove2.me/theorems/8d1643e3-0ad4-5a7a-b1ec-8dce7a5a8b3c
-- title:
--   Loc: res V exp S
-- statement:
--   The Loc construction uses the res V exp S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L249-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L249-L256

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
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.Loc.resV_expS {ι κ : Type} [Finite ι] {f : κ → ι} (hf : Function.Injective f) (g : MvPowerSeries ι (K0 p)) :
    resV f (expS p g) = expS p (resV f g) := by sorry
