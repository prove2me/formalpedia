-- Prove2me | Theorems.hex_cf.hex_a5.Thm_GlobalTheory_SgInf_WUnfold_Sset_subset
-- name    : GlobalTheory.SgInf.WUnfold.Sset_subset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:20:56.399204+00:00
-- url     : https://prove2.me/theorems/cfa528d8-d207-436b-83fa-b39e5d5935e9
-- title:
--   WUnfold: Sset subset
-- statement:
--   The WUnfold construction uses the Sset subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetNotGG.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetNotGG.lean#L21-L23

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_a1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetNotGG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.WUnfold
variable {k r : ℕ}

theorem GlobalTheory.SgInf.WUnfold.Sset_subset (z : Fin (2 * r + k + 1) → ℂ) : Sset k r z ⊆ GG k r := by sorry
