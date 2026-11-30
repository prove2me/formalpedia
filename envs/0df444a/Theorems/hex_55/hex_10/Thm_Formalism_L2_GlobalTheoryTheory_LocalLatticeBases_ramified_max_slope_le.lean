-- Prove2me | Theorems.hex_55.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_max_slope_le
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_max_slope_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:22:53.293285+00:00
-- url     : https://prove2.me/theorems/55109337-4f7a-52f3-9663-d55c834c9dda
-- title:
--   Local Lattice Bases: ramified max slope le
-- statement:
--   The Local Lattice Bases construction uses the ramified max slope le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedMaxSlopeLe.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedMaxSlopeLe.lean#L26-L35

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_max_slope_le (D : D7) (u : D.what₂.Word) (hne : (D.fm u).ramL ≠ ⊥) :
    (D.fm u).ramLat.muMax ≤ ((D.fm u).lat 0).muMax := by sorry
