-- Prove2me | Theorems.hex_61.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mem_conjLattice_iff_db1d44148c1a
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mem_conjLattice_iff_db1d44148c1a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:16.628488+00:00
-- url     : https://prove2.me/theorems/61d3af0d-81cc-55ee-bfc5-e32ade5ec429
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg mem conj Lattice iff db1d44148c1a: P2 M Ground Theory Heights  Heights Chowla Selberg mem conj Lattice iff db1d44148c1a
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg mem conj Lattice iff db1d44148c1a construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg mem conj Lattice iff db1d44148c1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L12-L17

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mem_conjLattice_iff_db1d44148c1a (Λ : Submodule ℤ ℂ) (z : ℂ) : z ∈ conjLattice Λ ↔ conj z ∈ Λ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«mem_conjLattice_iff» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mem_conjLattice_iff_db1d44148c1a
