-- Prove2me | Theorems.hex_96.hex_6b.Thm_LonelyShift_coverage
-- name    : LonelyShift.coverage
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:28:52.321615+00:00
-- url     : https://prove2.me/theorems/966b8cfd-00ea-5904-8ee7-2ae14790648a
-- title:
--   A failing instance covers every signed residue class
-- statement:
--   Let $q \le 2k$ be prime and suppose no speed in $S$ is divisible by $q$. If no time is lonely, then every class $\{b, -b\} \bmod q$ with $1 \le b \le (q-1)/2$ contains a speed. (`cls q v` $= \min(v \bmod q,\ q - v \bmod q)$ names the class of $v$.)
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

theorem LonelyShift.coverage {k q : ℕ} {S : Finset ℕ} (hp : q.Prime) (hb : q ≤ 2*k) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (fail : ¬ LonelyShift.Lonely k S) :
    Finset.Icc 1 ((q-1)/2) ⊆ S.image (LonelyShift.cls q) := by sorry
