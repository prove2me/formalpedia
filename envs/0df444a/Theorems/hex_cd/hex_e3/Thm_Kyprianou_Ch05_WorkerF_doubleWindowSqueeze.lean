-- Prove2me | Theorems.hex_cd.hex_e3.Thm_Kyprianou_Ch05_WorkerF_doubleWindowSqueeze
-- name    : Kyprianou.Ch05.WorkerF.doubleWindowSqueeze
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:39:52.386138+00:00
-- url     : https://prove2.me/theorems/cde3c4d9-e79a-48f5-b130-0da187429727
-- title:
--   Two nested window limits imply the target limit
-- statement:
--   Two successive limiting windows bound a real-valued function at infinity.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.doubleWindowSqueeze {I J : Type} (lC : Filter I) (lH : Filter J)
    [NeBot lC] [NeBot lH] (q : ℝ → ℝ) (a : ℝ)
    (lo hi : I → ℝ) (ell rr : I → J → ℝ)
    (L R : I → J → ℝ → ℝ)
    (hcL : Tendsto lo lC (nhds a)) (hcR : Tendsto hi lC (nhds a))
    (hhL : ∀ᶠ c in lC, Tendsto (ell c) lH (nhds (lo c)))
    (hhR : ∀ᶠ c in lC, Tendsto (rr c) lH (nhds (hi c)))
    (hlim : ∀ᶠ c in lC, ∀ᶠ h in lH,
      Tendsto (L c h) atTop (nhds (ell c h)) ∧
        Tendsto (R c h) atTop (nhds (rr c h)))
    (hbound : ∀ᶠ c in lC, ∀ᶠ h in lH, ∀ᶠ x in atTop,
      L c h x ≤ q x ∧ q x ≤ R c h x) :
    Tendsto q atTop (nhds a)  := by
  sorry
