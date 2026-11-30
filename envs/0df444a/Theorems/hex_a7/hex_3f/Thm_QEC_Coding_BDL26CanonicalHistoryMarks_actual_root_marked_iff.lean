-- Prove2me | Theorems.hex_a7.hex_3f.Thm_QEC_Coding_BDL26CanonicalHistoryMarks_actual_root_marked_iff
-- name    : QEC.Coding.BDL26CanonicalHistoryMarks.actual_root_marked_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T11:14:18.807287+00:00
-- url     : https://prove2.me/theorems/a73f947e-900d-42f2-b9e5-510943eef5aa
-- title:
--   BDL26 Canonical History Marks: actual root marked iff
-- statement:
--   The BDL26 Canonical History Marks construction uses the actual root marked iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalHistoryMarks.lean#L257-L260
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalHistoryMarks.lean#L257-L260

import Definitions.hex_71.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_PhysicalMarks
import Definitions.hex_65.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26CanonicalHistoryMarks
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks MultiscaleDecoder
open scoped Classical
variable (S : OddScale) (n : Nat) (sigma : Input S n)

theorem QEC.Coding.BDL26CanonicalHistoryMarks.actual_root_marked_iff (j : Nat) (s : Input S (2 * j)) :
    root S (2 * j) ∈ actualMarks S j s ↔
      ∃ v ∈ baseMarks S (2 * j) s, ∃ u, parent S 1 v = some u := by sorry
