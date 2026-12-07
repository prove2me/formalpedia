-- Prove2me | Theorems.hex_57.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PeriodLatticeCM_proof_b4027bd7b5fa
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PeriodLatticeCM_proof_b4027bd7b5fa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:41.916262+00:00
-- url     : https://prove2.me/theorems/571ef6bf-c9f8-5a1b-85cc-fcd0e37fbb03
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Period Lattice CM proof b4027bd7b5fa: P2 M Ground Theory Heights  Heights Chowla Selberg Period Lattice CM proof b4027bd7b5fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Period Lattice CM proof b4027bd7b5fa construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Period Lattice CM proof b4027bd7b5fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPeriodLatticeCM.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPeriodLatticeCM.lean#L15-L45

import Mathlib
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PeriodLatticeCM_proof_b4027bd7b5fa (S : PrimeDiscriminant K) (F : CMFamily K) :
    PeriodLatticeCM.Statement S F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PeriodLatticeCM».«proof» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PeriodLatticeCM_proof_b4027bd7b5fa
