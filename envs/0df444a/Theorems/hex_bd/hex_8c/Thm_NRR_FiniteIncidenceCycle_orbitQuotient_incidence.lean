-- Prove2me | Theorems.hex_bd.hex_8c.Thm_NRR_FiniteIncidenceCycle_orbitQuotient_incidence
-- name    : NRR.FiniteIncidenceCycle.orbitQuotient_incidence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:35:56.638932+00:00
-- url     : https://prove2.me/theorems/bd8ccd3b-339b-52c3-8ce4-bc94fea5b4df
-- title:
--   Finite Incidence Cycle: orbit Quotient incidence
-- statement:
--   The Finite Incidence Cycle construction uses the orbit Quotient incidence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitIncidenceQuotient.lean#L143-L147
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitIncidenceQuotient.lean#L143-L147

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Definitions.hex_3d.hex_a8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitIncidenceQuotient
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open scoped BigOperators
open NRR.FiniteIncidenceCycle
variable {R G : Type*} [CommRing R] [Group G] [Fintype G]
variable (C : FiniteIncidenceCycle R)
variable [MulAction G C.TopCell] [MulAction G C.Facet]

theorem NRR.FiniteIncidenceCycle.orbitQuotient_incidence
    (E : EquivariantData (G := G) C)
    (qf : FacetOrbit (G := G) C) (qt : TopOrbit (G := G) C) :
    (orbitQuotient (G := G) C E).incidence qf qt = orbitIncidence (G := G) C qf qt := by sorry

attribute [defeq] NRR.FiniteIncidenceCycle.orbitQuotient_incidence
