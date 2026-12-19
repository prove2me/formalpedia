-- Prove2me | Theorems.hex_d8.hex_2e.Thm_P06_IncidenceTensorVariableForget
-- name    : P06_IncidenceTensorVariableForget
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:20:49.391582+00:00
-- url     : https://prove2.me/theorems/d82e6fd0-2227-5cdb-9ed2-cee9038cf0b2
-- title:
--   Exact arbitrary-state variable and selector forget semantics
-- statement:
--   Over any commutative ring, for every finite variable bag and every coefficient tensor on that bag plus one variable, forgetting the variable and then interpreting the smaller tensor yields exactly the same ring element as interpreting the original tensor at the extended valuation. Introducing a variable and immediately forgetting it returns the original tensor. Forgetting a clause selector represents the sum of the false and true selector branches. The result is an arbitrary-state finite-bag local transition; it does not construct an entire tree-decomposition dynamic program, a compact IPS certificate, or a time/bit-complexity bound.
-- source:
--   Linear extension of the published finite-bag tensor model basis-state forget lemma.

import Definitions.hex_10.hex_c0.Def_P06_IncidenceTensorVariableForgetModel
open IncidenceIPS

theorem P06_IncidenceTensorVariableForget {R : Type} [CommRing R]
    {V Key : Type} [Fintype V] [DecidableEq V]
    (x : V → R) (xNew : R) (A : TensorState (R := R) (Sum V Unit))
    (B : TensorState (R := R) V)
    (T : TensorTable (R := R) (Key × Bool) V) (k : Key) :
    tensorRepresent x (tensorForgetVariable xNew A) =
      tensorRepresent (Sum.elim x (fun _ => xNew)) A ∧
    tensorForgetVariable xNew (tensorIntroduceVariable B) = B ∧
    tensorRepresent x (tableForgetClause T k) =
      tensorRepresent x (T (k, false)) + tensorRepresent x (T (k, true)) := by sorry
