-- Prove2me | Theorems.hex_87.hex_c4.Thm_Kyprianou_Ch06_WorkerC_boundedContactsFiniteLifetime
-- name    : Kyprianou.Ch06.WorkerC.boundedContactsFiniteLifetime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:09:49.655218+00:00
-- url     : https://prove2.me/theorems/87c4e97a-a7a7-564c-abfb-90a1930eebac
-- title:
--   Bounded maximum contacts imply finite local-time lifetime
-- statement:
--   A nondecreasing local time whose maximum contact set is bounded above is constant after that bound, and its total lifetime is finite.
-- source:
--   Kyprianou (2006), Theorem 6.10, bounded-supremum case.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.boundedContactsFiniteLifetime {Ω : Type} (X : NNReal → Ω → Real)
    (L : NNReal → Ω → NNReal) (w : Ω) (b : NNReal)
    (hm : Monotone (fun t => L t w))
    (hs : HasLocalTimeSupportAtMaximum X L w)
    (hc : MaximumContactTimes X w ⊆ Iic b) :
    (∀ t ≥ b, L t w = L b w) ∧
      sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ) =
        (L b w : WithTop NNReal) := by
  sorry
