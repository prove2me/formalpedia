-- Prove2me | Theorems.hex_c3.hex_7f.Thm_Erdos607_conditional_bound
-- name    : Erdos607.conditional_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:24:38.47122+00:00
-- url     : https://prove2.me/theorems/c37f7428-def8-52cf-8616-1a28a5a1f774
-- title:
--   Erdos607: conditional bound
-- statement:
--   For every `n ≥ 2`: if the number of PBD profile sets on an `n`-element
--       universe is at most `exp(c2 · √n)` for some c2 > 0, then the number of
--       multiplicity sets F(n) of `n`-point configurations in ℝ² is also at most
--       `exp(c2 · √n)`. The `n ≥ 2` restriction is the range where the bound is
--       meaningful (a single point determines no line), so the hypothesis is
--       non-vacuous.
--
--       The bound on PBD profile sets is Theorem 2.4 of
--       Colbourn–Phelps–Rödl, "Block Sizes in Pairwise Balanced Designs",
--       Canadian Mathematical Bulletin 27(3), 375–380 (1984).
--       Stated as hypothesis hCPR here; not proved in this file.
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L441-L459
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L441-L459

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607

theorem Erdos607.conditional_bound
    (hCPR : ∃ c2 > (0 : ℝ), ∀ n : ℕ, 2 ≤ n → (pbdProfileSets n).card < Real.exp (c2 * Real.sqrt (n : ℝ))) :
    ∃ c2 > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      Set.ncard { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P }
      < Real.exp (c2 * Real.sqrt (n : ℝ)) := by sorry
