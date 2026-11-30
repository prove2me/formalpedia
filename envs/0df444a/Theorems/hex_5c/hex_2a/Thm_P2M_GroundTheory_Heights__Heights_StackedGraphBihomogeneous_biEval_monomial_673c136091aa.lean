-- Prove2me | Theorems.hex_5c.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_monomial_673c136091aa
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_monomial_673c136091aa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:21.107375+00:00
-- url     : https://prove2.me/theorems/5c2a8d1a-26a2-5c1b-95e1-042144faa29c
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous bi Eval monomial 673c136091aa: P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous bi Eval monomial 673c136091aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous bi Eval monomial 673c136091aa construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous bi Eval monomial 673c136091aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L70-L80

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}

theorem P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_monomial_673c136091aa [Fintype T] (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    (m : (Σ κ, stackedBlocks T κ) →₀ ℕ) (c : ℤ) :
    biEval b b' (monomial m c) =
      C (C (formEvalFrac b b' (monomial m c)) * X () ^ (∑ s, m s)) * X () ^ (∑ s, secW s * m s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphBihomogeneous».«biEval_monomial» := P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_monomial_673c136091aa
