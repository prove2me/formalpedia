-- Prove2me | Theorems.hex_7e.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_eisensteinSum_conjLattice_65d9a1962c0b
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_eisensteinSum_conjLattice_65d9a1962c0b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:38.060701+00:00
-- url     : https://prove2.me/theorems/7eabd835-1db8-5e45-b5c8-1eedb8b06e89
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg eisenstein Sum conj Lattice 65d9a1962c0b: P2 M Ground Theory Heights  Heights Chowla Selberg eisenstein Sum conj Lattice 65d9a1962c0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg eisenstein Sum conj Lattice 65d9a1962c0b construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg eisenstein Sum conj Lattice 65d9a1962c0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L19-L28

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_eisensteinSum_conjLattice_65d9a1962c0b (Λ : Submodule ℤ ℂ) (n : ℕ) :
    eisensteinSum (conjLattice Λ) n = conj (eisensteinSum Λ n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«eisensteinSum_conjLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_eisensteinSum_conjLattice_65d9a1962c0b
