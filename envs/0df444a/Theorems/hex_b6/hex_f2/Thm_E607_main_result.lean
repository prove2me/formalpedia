-- Prove2me | Theorems.hex_b6.hex_f2.Thm_E607_main_result
-- name    : E607.main_result
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:32:33.27008+00:00
-- url     : https://prove2.me/theorems/b6f291b0-6aed-5219-967a-33c9d1b8d5f5
-- title:
--   E607: main result
-- statement:
--   Erdős 607 upper bound, conditional on Colbourn–Phelps–Rödl (1984)
--       Theorem 2.4. For every `n ≥ 2`, if the number of PBD profile sets on an
--       `n`-element universe is at most `exp(c2·√n)`, then the number of
--       multiplicity sets `F(n)` of `n`-point plane configurations is at most
--       `exp(c2·√n)`. The PBD profile-set bound is Theorem 2.4 of
--       Colbourn–Phelps–Rödl, "Block Sizes in Pairwise Balanced Designs",
--       Canadian Mathematical Bulletin 27(3), 375–380 (1984); it is a published
--       theorem taken as hypothesis `hCPR`, not re-proved here. The quantifier is
--       restricted to `n ≥ 2` — the range in which the bound is meaningful (a
--       single point determines no line) — so the hypothesis is non-vacuous.
--       Together with the Szemerédi–Trotter (1983) lower bound
--       `F(n) ≥ exp(c'·√n)` (cited, not re-proved), this pins
--       `F(n) = exp(Θ(√n))`.
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L444-L462
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L444-L462

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607
public section

theorem E607.main_result
    (hCPR : ∃ c2 > (0 : ℝ), ∀ n : ℕ, 2 ≤ n → (pbdProfileSets n).card < Real.exp (c2 * Real.sqrt (n : ℝ))) :
    ∃ c2 > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      Set.ncard { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P }
      < Real.exp (c2 * Real.sqrt (n : ℝ)) := by sorry
