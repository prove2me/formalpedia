-- Prove2me | Theorems.hex_d9.hex_3f.Thm_P06_ActualMycielskiSlotStepResult
-- name    : P06_ActualMycielskiSlotStepResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T12:28:37.328782+00:00
-- url     : https://prove2.me/theorems/d93fdfd6-6902-55f1-8d43-f755b5ccb262
-- title:
--   One finite-index Mycielski guarded slot-composition step
-- statement:
--   Over P = MvPolynomial Nat (ZMod 2), let V and E be finite old-vertex and old-edge index types. For q old colors, the old source index is V ⊕ (E × Fin q), carrying coverage slots for vertices and same-color conflict slots for edges. Given vertex variables x,y, apex variables w, edge endpoints, and an old certificate identity for each of the q+1 deleted-apex-color charts, the defined skip-color recoloring z and explicit coverage/edge source lifts specialize to apexGuard times the corresponding transformed old slot. The theorem composes these lifts with the old coefficient circuits, proving the ordered apex guard identity, native constant-one certificate, and all-zero-source zero certificate for this single step. No iterated full-graph theorem, degree bound, or DAG/size bound is claimed.
-- source:
--   P06 Mycielski actual finite-index one-step slot bridge.

import Definitions.hex_47.hex_a2.Def_P06_ActualMycielskiSlotStepModel
open P06ActualMycielskiSlotStep

theorem P06_ActualMycielskiSlotStepResult {q : Nat} {V E : Type}
    [Fintype V] [Fintype E]
    (w : Nat → P) (x y : V → Nat → P) (left right : E → V)
    (Q : Nat → Slot V E q → P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot V E q, Q a i * oldClause q x y left right a i) = 1) :
    apexCoverage (q + 1) w + guardSum (q + 1) w = 1 ∧
      (composedCertificate (q := q + 1) (apexCoverage (q + 1) w) Q
        (newClauseLift q w x y left right (guardPrefix w)) = 1 ∧
       composedCertificate (q := q + 1) 0 Q
         (zeroClauseLift q w x y left right (guardPrefix w)) = 0) := by sorry
