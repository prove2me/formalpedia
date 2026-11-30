-- Prove2me | Theorems.hex_4e.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_de
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:15.894632+00:00
-- url     : https://prove2.me/theorems/4e396faa-9e9a-5b50-b073-e8616571a992
-- title:
--   Pf: nc de
-- statement:
--   The Pf construction uses the nc de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSize.lean#L28-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSize.lean#L28-L68

import Definitions.hex_9f.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcLgpLe
import Definitions.hex_4e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSize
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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_de (X : Formalism.MainNotions.G.Inst D L) (Y : Formalism.MainNotions.G.LatInst D) (K : Formalism.MainNotions.G.Consts) (hT : GatTies D)
    (hL : Formalism.MainNotions.G.LatTied hT X Y) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (t0 : Formalism.MainNotions.G.HH D)
    (ht0 : t0 ∈ Formalism.MainNotions.G.reps X (D.what₂.places.resChar w)) (j : ℕ) (hj : j ∈ SizeData₂.lifts D)
    (h1 : 9 ≤ K.dl1) (h2 : 9 ≤ K.dl2) (hlog : 1 ≤ Real.logb (D.what₂.places.resChar w) (2 * L.sc.a))
    (hS : nc_Size D L Y u w hg t0 j) : nc_De D L X Y K u w hg t0 j := by sorry
