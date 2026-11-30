-- Prove2me | Theorems.hex_b5.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_first_4b87ca7945f9
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_first_4b87ca7945f9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:19.347961+00:00
-- url     : https://prove2.me/theorems/b5f52bf1-60be-5390-addd-3f88d4469311
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous form Eval Frac first 4b87ca7945f9: P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous form Eval Frac first 4b87ca7945f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous form Eval Frac first 4b87ca7945f9 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous form Eval Frac first 4b87ca7945f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L82-L85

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

theorem P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_first_4b87ca7945f9 (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    (t : T) : formEvalFrac b b' (X ⟨Sum.inl (), t⟩) = dualLatticeCoord b' ⟨(), t⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphBihomogeneous».«formEvalFrac_first» := P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_first_4b87ca7945f9
