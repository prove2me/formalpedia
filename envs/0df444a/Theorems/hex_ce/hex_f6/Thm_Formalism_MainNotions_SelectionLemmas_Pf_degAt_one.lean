-- Prove2me | Theorems.hex_ce.hex_f6.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_one
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.degAt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:06.713057+00:00
-- url     : https://prove2.me/theorems/cef644b9-50b4-51f4-bebe-2c0e932741ac
-- title:
--   Pf: deg At one
-- statement:
--   The Pf construction uses the deg At one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AllowedLettersOfLateRows.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AllowedLettersOfLateRows.lean#L93-L100

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_25.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AllowedLettersOfLateRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} {x : ι}

theorem Formalism.MainNotions.SelectionLemmas.Pf.degAt_one : DegAt x 0 (1 : MvPolynomial (ι × Fin n) R) := by sorry
