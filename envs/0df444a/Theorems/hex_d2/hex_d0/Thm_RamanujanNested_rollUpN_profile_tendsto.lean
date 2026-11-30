-- Prove2me | Theorems.hex_d2.hex_d0.Thm_RamanujanNested_rollUpN_profile_tendsto
-- name    : RamanujanNested.rollUpN_profile_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:39.988655+00:00
-- url     : https://prove2.me/theorems/d2d01778-00e1-48b2-a781-e8646ee5f1fc
-- title:
--   Ramanujan Nested: roll Up N profile tendsto
-- statement:
--   **Exact value for a profile with divergent `∑ 1/R_k`.** The truncations of the radical built
--   from `a_k = (R_k^n - 1)/R_{k+1}` converge to exactly `R_1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/ProfileGap.lean#L163-L202
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/ProfileGap.lean#L163-L202

module
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Definitions.hex_a9.hex_ff.Def_RamanujanNested_ProfileGap
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset Filter Topology

theorem RamanujanNested.rollUpN_profile_tendsto {n : ℕ} (hn : 1 ≤ n) (a R : ℕ → ℝ)
    (hR : ∀ k, 1 ≤ R (k + 1))
    (ha : ∀ k, R (k + 1) ^ n = 1 + a (k + 1) * R (k + 2))
    (hdiv : ¬ Summable (fun k => 1 / R (k + 1))) :
    Tendsto (fun d => rollUpN n a 1 d) atTop (𝓝 (R 1)) := by sorry
