-- Prove2me | Theorems.hex_c9.hex_2e.Thm_Formalism_MainNotions_Inhab_sizeDataLat_of_Vram_bot
-- name    : Formalism.MainNotions.Inhab.sizeDataLat_of_Vram_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:18:20.842262+00:00
-- url     : https://prove2.me/theorems/c92ecf71-fb21-4e4d-a5c8-d109e6c48dce
-- title:
--   Inhab: size Data Lat of Vram bot
-- statement:
--   The Inhab construction uses the size Data Lat of Vram bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesLat.lean#L169-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesLat.lean#L169-L178

import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_d8.hex_96.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.sizeDataLat_of_Vram_bot {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (Y : G.LatInst D) (K : G.Consts)
    (hV : ∀ u w hg, Y.Vram u w hg = ⊥) (hl : ∀ u w, L.lenMN u w = 0) (w : D.what₂.places.Pl) :
    G.LatticeLengthsAtPlace X Y K w := by sorry
