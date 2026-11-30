-- Prove2me | Theorems.hex_8f.hex_5d.Thm_Formalism_L2_SG_NonRelPf_hT_eq_coefX
-- name    : Formalism.L2.SG.NonRelPf.hT_eq_coefX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:52:55.844218+00:00
-- url     : https://prove2.me/theorems/8f5d8cee-9944-40ed-9abf-6eabf62a7ee2
-- title:
--   Non Rel Pf: h T eq coef X
-- statement:
--   The Non Rel Pf construction uses the h T eq coef X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L51-L63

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
variable (F : FlagG S r T)

theorem Formalism.L2.SG.NonRelPf.hT_eq_coefX (f : S.V) (a : Fin r) (hf : ∀ b, S.hT f (F.e b) = if b = a then 1 else 0) {x : S.V}
    (hx : x ∈ F.X) : S.hT f x = F.coefX x a := by sorry
