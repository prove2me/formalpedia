-- Prove2me | Theorems.hex_63.hex_af.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphFibre_finite_support_b653054de7e9
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphFibre_finite_support_b653054de7e9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:19.416708+00:00
-- url     : https://prove2.me/theorems/63af46d3-3311-5ee5-96df-8261a6891352
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Fibre finite support b653054de7e9: P2 M Ground Theory Heights  Heights Stacked Graph Fibre finite support b653054de7e9
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Fibre finite support b653054de7e9 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Fibre finite support b653054de7e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphFibre.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphFibre.lean#L32-L35

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_ab.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphFibre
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphFibre
variable {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphFibre_finite_support_b653054de7e9 (P : Ideal (MRing ι)) {n : ℕ} (L : Fin n → HermLine ι) (s : MRing ι) :
    (Function.support fun W => (divCycle P s W : ℝ) * vertWeight L W).Finite := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphFibre».«finite_support» := P2M_GroundTheory_Heights__Heights_StackedGraphFibre_finite_support_b653054de7e9
