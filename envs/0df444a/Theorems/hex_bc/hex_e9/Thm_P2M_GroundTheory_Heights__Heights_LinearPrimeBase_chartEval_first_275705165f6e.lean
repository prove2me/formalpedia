-- Prove2me | Theorems.hex_bc.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_first_275705165f6e
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_first_275705165f6e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:51.461192+00:00
-- url     : https://prove2.me/theorems/bce962a0-c577-4ea2-b054-8b1a4f85cd58
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval first 275705165f6e: P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval first 275705165f6e
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval first 275705165f6e construction uses the P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval first 275705165f6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L35-L37

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_first_275705165f6e (α : T → k) (M : T → Fin 1 → k) (a b : k) (t : T) :
    chartEval α M a b (graphFirst t) = α t * a⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeBase».«chartEval_first» := P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_first_275705165f6e
