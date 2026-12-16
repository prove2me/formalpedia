-- Prove2me | Theorems.hex_d9.hex_f1.Thm_LonelyShift_example_grid
-- name    : LonelyShift.example_grid
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:30:11.903482+00:00
-- url     : https://prove2.me/theorems/d9f1e9bd-3776-5902-aa9b-3bcbce5848a1
-- title:
--   Sixteen runners: every pivot shift fails on one example
-- statement:
--   The 15 speeds $S = \{10, 48, 51, 58, 59, 92, 98, 171, 178, 195, 198, 199, 219, 224, 304\}$ are not divisible by 31 and hit all 15 signed classes mod 31, and for every pivot $u \in S$ with inverse $a_u$ the time $t_u = (16ua_u + 15)/(31 \cdot 16u)$ puts some speed strictly closer than $1/16$ to the origin. So the pivot test at $q = 31$ cannot settle this instance.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *Moving off a rational grid* (2026). These are conditional criteria for the integer-speed Lonely Runner problem: they say what a counterexample must look like at a prime modulus $q$ with $k < q \le 2k$ ($k$ runners counting the stationary one). They do not prove a new case of the conjecture, which is known up to 13 runners (Rosenfeld 2025; Trakulthongchai 2025; Sungkawichai and Trakulthongchai 2026). For related modular methods see J. Barajas and O. Serra, *The Lonely Runner with Seven Runners* (2008). Priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), Moving off a rational grid: a perturbation criterion for the Lonely Runner problem, 2026

import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_f8.hex_2e.Def_LonelyShift

theorem LonelyShift.example_grid : LonelyShift.exampleSpeeds.card = 15 ∧ (∀ v ∈ LonelyShift.exampleSpeeds, ¬31 ∣ v) ∧
    (LonelyShift.exampleSpeeds.image (LonelyShift.cls 31)).card = 15 ∧
    ∀ u ∈ LonelyShift.exampleSpeeds, ∀ a : Fin 31, u*a.val%31 = 1 →
      ∃ v ∈ LonelyShift.exampleSpeeds, let r := v*(16*u*a.val+15) % (31*16*u)
                          r < 31*u ∨ 15*31*u < r := by sorry
