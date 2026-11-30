-- Prove2me | Theorems.hex_b2.hex_63.Thm_Kyprianou_Ch06_delayedInverseIsFirstStrictContact
-- name    : Kyprianou.Ch06.delayedInverseIsFirstStrictContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:41:16.05727+00:00
-- url     : https://prove2.me/theorems/b263650d-ee63-5786-81cd-e65362509ab9
-- title:
--   Delayed inverse clock is the first strictly later contact
-- statement:
--   Under the full Stieltjes support condition the strict inverse at the observed clock value equals the infimum of maximum-contact times strictly after the observation time.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem delayedInverseIsFirstStrictContact {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega) (a : NNReal)
    (hm : Monotone (fun t => L t w))
    (hs : HasLocalTimeSupportAtMaximum X L w) :
    inverseLocalTime L (L a w) w =
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | a < t ∧ t ∈ MaximumContactTimes X w}) := by
  sorry
end Kyprianou.Ch06
