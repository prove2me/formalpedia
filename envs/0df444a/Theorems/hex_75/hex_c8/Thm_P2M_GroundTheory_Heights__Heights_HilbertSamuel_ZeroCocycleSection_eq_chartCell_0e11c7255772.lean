-- Prove2me | Theorems.hex_75.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_eq_chartCell_0e11c7255772
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_eq_chartCell_0e11c7255772
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:51:53.298451+00:00
-- url     : https://prove2.me/theorems/75c8ffe4-7396-44ca-baff-1a6f3e25984e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section eq chart Cell 0e11c7255772: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section eq chart Cell 0e11c7255772
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section eq chart Cell 0e11c7255772 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section eq chart Cell 0e11c7255772 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L180-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L180-L191

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_eq_chartCell_0e11c7255772 {J : KH.Cell K ι 0} {c : ∀ k, ι k} (hc : ∀ k, c k ∈ J.1 k) : J = chartCell c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«eq_chartCell» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_eq_chartCell_0e11c7255772
