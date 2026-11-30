-- Prove2me | Theorems.hex_69.hex_51.Thm_PositivityTheory_RgHe_Dec_abs_le_shift
-- name    : PositivityTheory.RgHe.Dec.abs_le_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T14:34:12.23671+00:00
-- url     : https://prove2.me/theorems/69517e7a-fd07-5f69-b1c0-2b38ba1ab684
-- title:
--   Dec: abs le shift
-- statement:
--   The Dec construction uses the abs le shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/OccurrenceOfWalk.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/OccurrenceOfWalk.lean#L17-L27

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}

theorem PositivityTheory.RgHe.Dec.abs_le_shift {x y : ℝ} {p q : ℕ} (h1 : x ≤ y → p ≤ q) (h2 : y ≤ x → q ≤ p) :
    |x - y| ≤ |(x + p) - (y + q)| := by sorry
