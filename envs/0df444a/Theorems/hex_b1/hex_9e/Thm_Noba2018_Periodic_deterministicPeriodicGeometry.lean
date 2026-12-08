-- Prove2me | Theorems.hex_b1.hex_9e.Thm_Noba2018_Periodic_deterministicPeriodicGeometry
-- name    : Noba2018.Periodic.deterministicPeriodicGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:23:16.706327+00:00
-- url     : https://prove2.me/theorems/b19ef554-8dfd-57e2-a1e2-867f82ac75e3
-- title:
--   Zero-barrier payments on a deterministic positive-drift path
-- statement:
--   Identify the first lump and subsequent drift increments and show that the barrier policy never ruins.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.deterministicPeriodicGeometry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (T : ℕ → Ω → ℝ≥0)
    (ω : Ω) (x : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ L.c)
    (hpath : ∀ t : ℝ≥0, L.X t ω = L.c*(t : ℝ))
    (hmono : StrictMono (fun n => T n ω))
    (hcount : ∀ n t, T n ω ≤ t ↔ n < count T t ω) :
    (∀ n, barrierPayments L x 0 T n ω =
      (if n=0 then x else 0)+L.c*((T n ω : ℝ) -
        (match n with | 0 => 0 | j+1 => (T j ω : ℝ)))) ∧
      ruin L x T (barrierPayments L x 0 T) ω = ⊤ := by sorry
