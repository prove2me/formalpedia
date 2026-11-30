-- Prove2me | Theorems.hex_a1.hex_75.Thm_Montgomery2016_isFracCliqueDecomp_of_load
-- name    : Montgomery2016.isFracCliqueDecomp_of_load
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:27:08.479278+00:00
-- url     : https://prove2.me/theorems/a175e4e1-7dd6-4835-a473-34622714d5ab
-- title:
--   Montgomery2016: is Frac Clique Decomp of load
-- statement:
--   Loads one on every edge give a fractional decomposition.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/MontgomerySolution.lean#L53-L67
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/MontgomerySolution.lean#L53-L67

module
public import Mathlib
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Definitions.hex_4a.hex_d2.Def_MontgomerySolution
set_option autoImplicit true
@[expose] public section
public section
open Montgomery2016
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Montgomery2016.isFracCliqueDecomp_of_load {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Finset V → ℝ} (h0 : ∀ t, 0 ≤ w t)
    (h1 : ∀ p q, G.Adj p q → Montgomery.load r G w p q = 1) :
    IsFracCliqueDecomp G r w := by sorry
