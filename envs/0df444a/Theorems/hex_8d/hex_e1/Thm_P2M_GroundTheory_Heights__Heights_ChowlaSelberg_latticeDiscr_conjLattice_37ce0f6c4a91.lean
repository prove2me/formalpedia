-- Prove2me | Theorems.hex_8d.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_conjLattice_37ce0f6c4a91
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_conjLattice_37ce0f6c4a91
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:15.216104+00:00
-- url     : https://prove2.me/theorems/8de12835-f6fd-5b97-839d-fcfc3102ea34
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg lattice Discr conj Lattice 37ce0f6c4a91: P2 M Ground Theory Heights  Heights Chowla Selberg lattice Discr conj Lattice 37ce0f6c4a91
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg lattice Discr conj Lattice 37ce0f6c4a91 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg lattice Discr conj Lattice 37ce0f6c4a91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L30-L32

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_conjLattice_37ce0f6c4a91 (Λ : Submodule ℤ ℂ) :
    latticeDiscr (conjLattice Λ) = conj (latticeDiscr Λ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«latticeDiscr_conjLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_conjLattice_37ce0f6c4a91
