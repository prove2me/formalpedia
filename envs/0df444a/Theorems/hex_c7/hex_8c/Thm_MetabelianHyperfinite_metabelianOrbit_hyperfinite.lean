-- Prove2me | Theorems.hex_c7.hex_8c.Thm_MetabelianHyperfinite_metabelianOrbit_hyperfinite
-- name    : MetabelianHyperfinite.metabelianOrbit_hyperfinite
-- status  : Proved
-- author  : @username
-- created : 2026-12-11T06:49:13.950584+00:00
-- url     : https://prove2.me/theorems/c78c425f-4959-5ec1-a3ad-4a52a8561024
-- title:
--   Theorem 1.1 — Hyperfiniteness of metabelian actions
-- statement:
--   Let $G$ be a countable metabelian group acting Borelly on a standard Borel space $X$. Then its orbit equivalence relation is hyperfinite.
-- source:
--   Hyperfiniteness of Borel actions of countable metabelian groups, supplied manuscript, December 11, 2026, SHA-256 57874532bb3baebb633302b9c9bb2a66fa75e867bc9d7c5650082c03001b2188, Theorem 1.1

import Definitions.hex_d4.hex_f8.Def_HellmanLevy_CBER_IsHyperfinite
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit false

namespace MetabelianHyperfinite

theorem metabelianOrbit_hyperfinite (G X : Type*) [Group G] [Countable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] (hG : IsMulCommutative (commutator G)) :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by sorry

end MetabelianHyperfinite
