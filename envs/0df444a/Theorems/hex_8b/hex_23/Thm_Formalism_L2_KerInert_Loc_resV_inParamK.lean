-- Prove2me | Theorems.hex_8b.hex_23.Thm_Formalism_L2_KerInert_Loc_resV_inParamK
-- name    : Formalism.L2.KerInert.Loc.resV_inParamK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:07:47.45221+00:00
-- url     : https://prove2.me/theorems/8b232009-a236-52fd-9cf5-8531adbc20e9
-- title:
--   Loc: res V in Param K
-- statement:
--   The Loc construction uses the res V in Param K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L238-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L238-L242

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

theorem Formalism.L2.KerInert.Loc.resV_inParamK {ι κ : Type} [Finite ι] [Finite κ] {f : κ → ι} (hf : Function.Injective f)
    (K1 : Type) [Field K1] [Algebra (K0 p) K1] (g : MvPowerSeries ι K1) :
    resV f (inParamK p K1 g) = inParamK p K1 (resV f g) := by sorry
