-- Prove2me | Theorems.hex_b1.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_loc
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:14.984962+00:00
-- url     : https://prove2.me/theorems/b12a5cb7-955f-5aa1-8bf6-0fb82dcc563b
-- title:
--   Pf: nc loc
-- statement:
--   The Pf construction uses the nc loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NumericalClosedOfNeed.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NumericalClosedOfNeed.lean#L12-L19

import Definitions.hex_e4.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcModsub
import Definitions.hex_4d.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalClosedOfNeed
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
open Classical

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_loc (X : Formalism.MainNotions.G.Inst D L) (Y : Formalism.MainNotions.G.LatInst D) (K : Formalism.MainNotions.G.Consts) (hT : GatTies D)
    (hL : Formalism.MainNotions.G.LatTied hT X Y) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (t0 : Formalism.MainNotions.G.HH D)
    (ht0 : t0 ∈ Formalism.MainNotions.G.reps X (D.what₂.places.resChar w)) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    nc_Loc D L X Y K hT u w hg t0 j := by sorry
