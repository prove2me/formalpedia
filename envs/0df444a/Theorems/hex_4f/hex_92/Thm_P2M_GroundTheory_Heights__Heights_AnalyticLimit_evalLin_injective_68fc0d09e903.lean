-- Prove2me | Theorems.hex_4f.hex_92.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_evalLin_injective_68fc0d09e903
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_evalLin_injective_68fc0d09e903
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:10:23.92771+00:00
-- url     : https://prove2.me/theorems/4f92855b-5365-5f73-9687-0d4befea50f8
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit eval Lin injective 68fc0d09e903: P2 M Ground Theory Heights  Heights Analytic Limit eval Lin injective 68fc0d09e903
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit eval Lin injective 68fc0d09e903 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit eval Lin injective 68fc0d09e903 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Convergence.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Convergence.lean#L149-L150

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_37.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Convergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_evalLin_injective_68fc0d09e903 (σ : Type*) (N : ℕ) : Function.Injective (evalLin σ N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«evalLin_injective» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_evalLin_injective_68fc0d09e903
