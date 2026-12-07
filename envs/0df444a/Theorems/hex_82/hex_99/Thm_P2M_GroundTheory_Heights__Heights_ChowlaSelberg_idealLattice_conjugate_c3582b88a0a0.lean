-- Prove2me | Theorems.hex_82.hex_99.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_conjugate_c3582b88a0a0
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_conjugate_c3582b88a0a0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:47.280734+00:00
-- url     : https://prove2.me/theorems/8299611c-09a1-5612-b6cc-546068cc6ea8
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice conjugate c3582b88a0a0: P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice conjugate c3582b88a0a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice conjugate c3582b88a0a0 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice conjugate c3582b88a0a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L48-L57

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_conjugate_c3582b88a0a0 (σ : K →+* ℂ) (I : FractionalIdeal (𝓞 K)⁰ K) :
    idealLattice (ComplexEmbedding.conjugate σ) I = conjLattice (idealLattice σ I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«idealLattice_conjugate» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_conjugate_c3582b88a0a0
