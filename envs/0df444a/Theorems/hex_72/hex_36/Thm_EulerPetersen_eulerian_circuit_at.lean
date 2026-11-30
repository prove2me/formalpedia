-- Prove2me | Theorems.hex_72.hex_36.Thm_EulerPetersen_eulerian_circuit_at
-- name    : EulerPetersen.eulerian_circuit_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T17:51:38.955673+00:00
-- url     : https://prove2.me/theorems/72369afb-4476-5549-ad06-34abd9a21355
-- title:
--   Euler Petersen: eulerian circuit at
-- statement:
--   The Euler Petersen construction uses the eulerian circuit at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/euler-petersen/blob/02c3f1a5327c5f066938860bb07e9fce226b36ca/Solution.lean#L33-L35
-- source:
--   https://github.com/jtraverso/euler-petersen/blob/02c3f1a5327c5f066938860bb07e9fce226b36ca/Solution.lean#L33-L35

module
public import Definitions.hex_6b.hex_f3.Def_Euler
public import Definitions.hex_a9.hex_1d.Def_EulerPetersen_Solution
set_option autoImplicit true
@[expose] public section
public section
open EulerPetersen
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem EulerPetersen.eulerian_circuit_at (hconn : G.Connected) (heven : ∀ v, Even (G.degree v)) (a : V) :
    ∃ p : G.Walk a a, p.IsEulerian := by sorry
