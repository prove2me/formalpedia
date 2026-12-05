-- Prove2me | Theorems.hex_a7.hex_6d.Thm_GlobalTheory_SobolevHaar_ofReal_list_sum_le
-- name    : GlobalTheory.SobolevHaar.ofReal_list_sum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:58:09.760789+00:00
-- url     : https://prove2.me/theorems/a76dfe0a-4763-5971-bc1d-14269ec0e521
-- title:
--   Sobolev Haar: of Real list sum le
-- statement:
--   The Sobolev Haar construction uses the of Real list sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevValueAtOneFixedCompactDiagSignUnitary.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevValueAtOneFixedCompactDiagSignUnitary.lean#L9-L15

import Mathlib
import Definitions.hex_46.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevInequalityAtOneIndefiniteUnitary
import Definitions.hex_f8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevValueAtOneFixedCompactDiagSignUnitary
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S
open scoped ENNReal
open GlobalTheory GlobalTheory.SobolevHaar

theorem GlobalTheory.SobolevHaar.ofReal_list_sum_le {α : Type} (S : List α) (f : α → ℝ) :
    ENNReal.ofReal (S.map f).sum ≤ (S.map fun a => ENNReal.ofReal (f a)).sum := by sorry
