-- Prove2me | Theorems.hex_b7.hex_6a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_lsz_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nd_lsz_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:29:17.254699+00:00
-- url     : https://prove2.me/theorems/b76aeced-11d3-58af-bf12-d03ae5f783e6
-- title:
--   Pf: nd lsz le
-- statement:
--   The Pf construction uses the nd lsz le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdLszLe.lean#L38-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdLszLe.lean#L38-L74

import Definitions.hex_d4.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeNeedPrice
import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {p : ℕ} {G : Formalism.MainNotions.G.GAtP p} (Fl : Formalism.MainNotions.G.Fills G) (v : Fin G.P.nV)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nd_lsz_le (s : Fin (G.P.n' v)) (hm : 2 ≤ G.P.m) (j : ℕ) (hj : 1 ≤ j) :
    lsz Fl.t (Fl.TT v) (G.P.lam0 v) (Fl.w v) j s ≤ (NN G.P.m Fl.t j : ℤ) * ((Fl.c : ℤ) + Fl.w v j s) := by sorry
