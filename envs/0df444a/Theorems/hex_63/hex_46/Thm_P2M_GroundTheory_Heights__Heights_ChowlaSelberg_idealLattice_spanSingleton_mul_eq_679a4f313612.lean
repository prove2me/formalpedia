-- Prove2me | Theorems.hex_63.hex_46.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_eq_679a4f313612
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_eq_679a4f313612
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:55.243513+00:00
-- url     : https://prove2.me/theorems/6346a493-c26b-5ec4-b985-1759d35a04fc
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice span Singleton mul eq 679a4f313612: P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice span Singleton mul eq 679a4f313612
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice span Singleton mul eq 679a4f313612 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice span Singleton mul eq 679a4f313612 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L18-L29

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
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
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
omit [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_eq_679a4f313612 (σ : K →+* ℂ) (x : K) (J : FractionalIdeal (𝓞 K)⁰ K) :
    idealLattice σ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x * J) =
      scaleLattice (σ x) (idealLattice σ J) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«idealLattice_spanSingleton_mul_eq» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_eq_679a4f313612
