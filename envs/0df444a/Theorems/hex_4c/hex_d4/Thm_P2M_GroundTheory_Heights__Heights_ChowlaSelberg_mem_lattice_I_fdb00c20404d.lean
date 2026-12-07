-- Prove2me | Theorems.hex_4c.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mem_lattice_I_fdb00c20404d
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mem_lattice_I_fdb00c20404d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:16.020655+00:00
-- url     : https://prove2.me/theorems/4cd4ad28-9682-51ab-b546-0b053a9333ce
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg mem lattice I fdb00c20404d: P2 M Ground Theory Heights  Heights Chowla Selberg mem lattice I fdb00c20404d
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg mem lattice I fdb00c20404d construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg mem lattice I fdb00c20404d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/StatementsWitness.lean#L132-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/StatementsWitness.lean#L132-L139

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsWitness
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian Module IntermediateField
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mem_lattice_I_fdb00c20404d {z : ℂ} :
    z ∈ (latticeOfTau UpperHalfPlane.I).lattice ↔ ∃ m n : ℤ, z = (m : ℂ) * Complex.I + n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«mem_lattice_I» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mem_lattice_I_fdb00c20404d
