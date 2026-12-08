-- Prove2me | Theorems.hex_96.hex_14.Thm_Noba2018_Periodic_deterministicPolicyPrefixBound
-- name    : Noba2018.Periodic.deterministicPolicyPrefixBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:33:27.740092+00:00
-- url     : https://prove2.me/theorems/961402d4-3d43-56dd-92d4-8666416688f2
-- title:
--   Prefix cash bound for deterministic periodic policies
-- statement:
--   For any admissible policy, its cumulative paid reserve at the observations cannot exceed the available positive-drift cash.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.deterministicPolicyPrefixBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (x : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ L.c)
    (hpath : ∀ t : ℝ≥0, L.X t ω = L.c*(t : ℝ))
    (hmono : StrictMono (fun n => T n ω))
    (hcap : ∀ n : ℕ, a n ω ≤ max 0 (available L x T a n ω)) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), a j ω) ≤ x+L.c*(T n ω : ℝ) := by sorry
