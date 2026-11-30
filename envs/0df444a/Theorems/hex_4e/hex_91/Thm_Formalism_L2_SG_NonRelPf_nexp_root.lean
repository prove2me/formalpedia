-- Prove2me | Theorems.hex_4e.hex_91.Thm_Formalism_L2_SG_NonRelPf_nexp_root
-- name    : Formalism.L2.SG.NonRelPf.nexp_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:53:47.423608+00:00
-- url     : https://prove2.me/theorems/4e91af9c-8276-4c68-acd4-61231e8f02e6
-- title:
--   Non Rel Pf: nexp root
-- statement:
--   The Non Rel Pf construction uses the nexp root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L210-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L210-L259

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod
variable {F : FlagG S r T} {Y : Module.End E S.V} (s : E)
variable {s}

theorem Formalism.L2.SG.NonRelPf.nexp_root (hY : Y ∈ F.LieN) (f : S.V) (a : Fin r)
    (hf : ∀ b, S.hT f (F.e b) = if b = a then 1 else 0) (hfz : S.hT f F.z = 0) :
    S.hT f (nexp Y s (F.fvec a.succ)) = s * F.coefX (Y (F.fvec a.succ)) a := by sorry
