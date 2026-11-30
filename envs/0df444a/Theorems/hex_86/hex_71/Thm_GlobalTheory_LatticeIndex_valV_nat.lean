-- Prove2me | Theorems.hex_86.hex_71.Thm_GlobalTheory_LatticeIndex_valV_nat
-- name    : GlobalTheory.LatticeIndex.valV_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:00:53.488291+00:00
-- url     : https://prove2.me/theorems/86712ddc-4d27-50a3-9ea6-ee8026bb8af2
-- title:
--   Lattice Index: val V nat
-- statement:
--   The Lattice Index construction uses the val V nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L394-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L394-L408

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

theorem GlobalTheory.LatticeIndex.valV_nat (T : CDVR) {k ℓ : ℕ} (hk : Nat.Coprime k ℓ) (hl : ¬ IsUnit (ℓ : T.V)) : valV T.V (k : T.Fr) = 1 := by sorry
