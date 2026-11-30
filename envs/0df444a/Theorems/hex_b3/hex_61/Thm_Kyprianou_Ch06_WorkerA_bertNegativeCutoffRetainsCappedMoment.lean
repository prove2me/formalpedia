-- Prove2me | Theorems.hex_b3.hex_61.Thm_Kyprianou_Ch06_WorkerA_bertNegativeCutoffRetainsCappedMoment
-- name    : Kyprianou.Ch06.WorkerA.bertNegativeCutoffRetainsCappedMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:52:21.264921+00:00
-- url     : https://prove2.me/theorems/b3617d88-80b3-5229-9139-9c10f0b4e476
-- title:
--   Finer negative cutoff uniformly retains half the capped moment
-- statement:
--   If the discarded negative first moment below d is at most half the full capped moment at e, where d<=e, the negative finite restriction above d retains at least half the full capped moment at every cap x>=e.
-- source:
--   Specialised Maller (2018) approximation argument; diagonal cutoff comparison.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertNegativeCutoffRetainsCappedMoment (mu : Measure Real) (e d : Real) (he : 0 < e)
    (hd : 0 < d) (hde : d ≤ e)
    (hfin : ∀ x > 0, (∫⁻ u in Ioi (0 : Real),
      ENNReal.ofReal (min x u) ∂mu) < ⊤)
    (hsmall : (∫⁻ u in Ioo (0 : Real) d, ENNReal.ofReal u ∂mu).toReal ≤
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min e u) ∂mu).toReal / 2) :
    ∀ x ≥ e,
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu).toReal / 2 ≤
        (∫⁻ u in Ici d, ENNReal.ofReal (min x u) ∂mu).toReal := by
  sorry
