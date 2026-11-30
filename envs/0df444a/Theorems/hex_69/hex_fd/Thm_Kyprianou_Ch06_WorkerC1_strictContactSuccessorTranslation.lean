-- Prove2me | Theorems.hex_69.hex_fd.Thm_Kyprianou_Ch06_WorkerC1_strictContactSuccessorTranslation
-- name    : Kyprianou.Ch06.WorkerC1.strictContactSuccessorTranslation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:16:50.9535+00:00
-- url     : https://prove2.me/theorems/69fdbe2f-c610-5d3f-b66d-75cd7847f266
-- title:
--   Strict delayed contact successor commutes with finite restart translation
-- statement:
--   If the shifted contact set is the translation of the original contact set after a finite restart time, the strict delayed successor of a shifted epoch translated back is the original strict delayed successor of the translated epoch.
-- source:
--   Regenerative local-time mesh translation.

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.strictContactSuccessorTranslation
    (C D : Set NNReal) (s d : NNReal)
    (hD : ∀ t : NNReal, t ∈ D ↔ s+t ∈ C)
    (a : WithTop NNReal) :
    (s : WithTop NNReal) +
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | a + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ D}) =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | ((s : WithTop NNReal) + a) + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C}) := by
  sorry
