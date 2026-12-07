-- Prove2me | Theorems.hex_77.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_conjLattice_9ff1c08528ef
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_conjLattice_9ff1c08528ef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:12.69243+00:00
-- url     : https://prove2.me/theorems/77b460dc-3eee-51ff-a924-9d3f3161b67c
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area conj Lattice 9ff1c08528ef: P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area conj Lattice 9ff1c08528ef
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area conj Lattice 9ff1c08528ef construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area conj Lattice 9ff1c08528ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L41-L46

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_e9.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_conjLattice_9ff1c08528ef (L : PeriodPair) :
    latticeArea (conjLattice L.lattice) = latticeArea L.lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«latticeArea_conjLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_conjLattice_9ff1c08528ef
