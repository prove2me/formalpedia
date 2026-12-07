-- Prove2me | Theorems.hex_a6.hex_23.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_idealLattice_of_cmRing_le_a684869e7b89
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_idealLattice_of_cmRing_le_a684869e7b89
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:48.501696+00:00
-- url     : https://prove2.me/theorems/a6235f00-d8db-5bea-b22f-4d822ca52d5a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg exists ideal Lattice of cm Ring le a684869e7b89: P2 M Ground Theory Heights  Heights Chowla Selberg exists ideal Lattice of cm Ring le a684869e7b89
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg exists ideal Lattice of cm Ring le a684869e7b89 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg exists ideal Lattice of cm Ring le a684869e7b89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L61-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L61-L145

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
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
open NumberField Module GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian WeierstrassCurve
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
omit [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_idealLattice_of_cmRing_le_a684869e7b89 (hK : finrank ℚ K = 2) [IsTotallyComplex K]
    (σ : K →+* ℂ) (L : PeriodPair) (hL : cmRing σ ≤ latticeEnd L) :
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : ℂ), c ≠ 0 ∧
      (L.lattice : Set ℂ) = (c * ·) '' idealLattice σ I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«exists_idealLattice_of_cmRing_le» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_idealLattice_of_cmRing_le_a684869e7b89
