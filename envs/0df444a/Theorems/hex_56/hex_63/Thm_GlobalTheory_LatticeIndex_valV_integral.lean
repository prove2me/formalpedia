-- Prove2me | Theorems.hex_56.hex_63.Thm_GlobalTheory_LatticeIndex_valV_integral
-- name    : GlobalTheory.LatticeIndex.valV_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:01:02.267007+00:00
-- url     : https://prove2.me/theorems/56631b88-e33c-5a7b-93af-e4da7dde0d8e
-- title:
--   Lattice Index: val V integral
-- statement:
--   The Lattice Index construction uses the val V integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L389-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L389-L392

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex

theorem GlobalTheory.LatticeIndex.valV_integral (T : CDVR) {x : T.Fr} (hx : IsIntegral ℤ x) : valV T.V x ≤ 1 := by sorry
