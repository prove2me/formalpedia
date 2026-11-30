-- Prove2me | Theorems.hex_4b.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_cellMon_chart_c8dfe3b82d02
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_cellMon_chart_c8dfe3b82d02
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:26:39.127833+00:00
-- url     : https://prove2.me/theorems/4b5a05ba-f25e-59e1-b9e2-70e0169ce1ed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section mem cell Mon chart c8dfe3b82d02: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section mem cell Mon chart c8df
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section mem cell Mon chart c8dfe3b82d02 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section mem cell Mon chart c8dfe3b82d02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L193-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L193-L209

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_cellMon_chart_c8dfe3b82d02 {c : ∀ k, ι k} {t : MRing ι} (ht : t ∈ KH.cellMon ℤ (chartCell c).1) :
    ∃ e : K → ℕ, t = cmon c e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«mem_cellMon_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_cellMon_chart_c8dfe3b82d02
