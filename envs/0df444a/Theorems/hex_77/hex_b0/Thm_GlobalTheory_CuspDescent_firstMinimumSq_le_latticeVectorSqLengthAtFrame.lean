-- Prove2me | Theorems.hex_77.hex_b0.Thm_GlobalTheory_CuspDescent_firstMinimumSq_le_latticeVectorSqLengthAtFrame
-- name    : GlobalTheory.CuspDescent.firstMinimumSq_le_latticeVectorSqLengthAtFrame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:19:54.607112+00:00
-- url     : https://prove2.me/theorems/77b01158-9997-5f56-b37e-e486d153a683
-- title:
--   Cusp Descent: first Minimum Sq le lattice Vector Sq Length At Frame
-- statement:
--   The Cusp Descent construction uses the first Minimum Sq le lattice Vector Sq Length At Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L198-L201

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.CuspDescent.firstMinimumSq_le_latticeVectorSqLengthAtFrame {x : Frame X.Ψ r} (hx : x ∈ X.dom) {v : X.Λ} (hv : v ≠ 0) : X.firstMinimumSq x ≤ sqLen X x v := by sorry
