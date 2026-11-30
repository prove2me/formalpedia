-- Prove2me | Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
-- name    : Kyprianou.Ch06.WorkerC.markedInverseCountThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:33:08.213549+00:00
-- url     : https://prove2.me/theorems/8c132fb5-668a-5234-9d56-92f9409ce172
-- title:
--   Marked inverse clock equals the contact-count threshold time
-- statement:
--   If a level lies between the cumulative marks before and after index n, its strict inverse clock is exactly the first time at which the positive contact count reaches n, including infinite inverse times.
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.10.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.markedInverseCountThreshold {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (N : NNReal → Nat) (M : Nat → NNReal)
    (hL : ∀ t, L t w = ∑ i ∈ Finset.range (N t+1), M i)
    (s : NNReal) (n : Nat)
    (hlo : (∑ i ∈ Finset.range n, M i) ≤ s)
    (hhi : s < ∑ i ∈ Finset.range (n+1), M i) :
    inverseLocalTime L s w =
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ N t}) := by
  sorry
