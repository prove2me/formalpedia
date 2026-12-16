-- Prove2me | Theorems.hex_ab.hex_ef.Thm_LonelyShift_example_lonely
-- name    : LonelyShift.example_lonely
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:30:18.517189+00:00
-- url     : https://prove2.me/theorems/abef1438-c7da-555c-bb94-8a20143c690e
-- title:
--   The same example is lonely
-- statement:
--   The 15-speed example of `example_grid` does have a lonely time for sixteen runners: $t = 3/20$ keeps every speed at distance at least $3/20 > 1/16$. So failure of every pivot shift at $q = 31$ does not mean failure of loneliness.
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

theorem LonelyShift.example_lonely : LonelyShift.Lonely 16 LonelyShift.exampleSpeeds := by sorry
