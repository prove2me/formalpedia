-- Prove2me | Theorems.hex_88.hex_6e.Thm_Kyprianou_Ch06_WorkerC_markedInverseContactAndResidual
-- name    : Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:35:59.173637+00:00
-- url     : https://prove2.me/theorems/886e633b-6135-481a-b0bf-b1100a31610b
-- title:
--   Marked inverse contact and residual-mark clock decomposition
-- statement:
--   For a locally finite marked contact clock and a finite inverse level in mark interval n, the inverse is the nth contact (zero for n=0), its count is exactly n, and the shifted clock is the residual of mark n plus the sum of subsequent marks at positive shifted contacts.
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.10.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- At a finite inverse level, the shifted clock consists of the unused
part of the current mark followed by the subsequent complete marks. -/

theorem Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal)
    (hL : ∀ t, L t w = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i)
    (s u : NNReal) (n : Nat)
    (hlo : (∑ i ∈ Finset.range n, M i) ≤ s)
    (hhi : s < ∑ i ∈ Finset.range (n+1), M i)
    (hu : inverseLocalTime L s w = (u : WithTop NNReal)) :
    (n = 0 ∧ u = 0 ∨ 0 < n ∧ 0 < u ∧ u ∈ C) ∧
    (C ∩ Ioc 0 u).ncard = n ∧
    ∀ v : NNReal,
      L (u+v) w - s =
        ((∑ i ∈ Finset.range (n+1), M i)-s) +
        ∑ j ∈ Finset.range ({r : NNReal | 0 < r ∧ r ≤ v ∧ u+r ∈ C}).ncard,
          M (n+1+j) := by
  sorry
