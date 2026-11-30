-- Prove2me | Theorems.hex_b2.hex_c9.Thm_OpenMath_WOWII19_conjecture19
-- name    : OpenMath.WOWII19.conjecture19
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T19:38:20.07304+00:00
-- url     : https://prove2.me/theorems/b2c90f8d-ac1a-58da-899e-78ecb595404c
-- title:
--   WOWII19: conjecture19
-- statement:
--   **WOWII Conjecture 19** (statement verbatim from formal-conjectures).
--
--   Source: https://github.com/v3ai/openmath/blob/a5525a12ad7c35c64ac14839f505ee2624016401/OpenMath/WOWII19.lean#L263-L350
-- source:
--   https://github.com/v3ai/openmath/blob/a5525a12ad7c35c64ac14839f505ee2624016401/OpenMath/WOWII19.lean#L263-L350

module
public import Definitions.hex_68.hex_af.Def_OpenMath_Common
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_bc.hex_68.Def_OpenMath_WOWII19
set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedSectionVars false
open OpenMath OpenMath.WOWII19
open SimpleGraph Finset OpenMath
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {G : SimpleGraph α}

theorem OpenMath.WOWII19.conjecture19 (G : SimpleGraph α) [Nontrivial α] (h_conn : G.Connected) :
    ⌊(∑ v ∈ Finset.univ, ((G.eccent v).toNat : ℝ)) / (Fintype.card α : ℝ) +
      sSup (Set.range (indepNeighbors G))⌋ ≤ b G := by sorry
