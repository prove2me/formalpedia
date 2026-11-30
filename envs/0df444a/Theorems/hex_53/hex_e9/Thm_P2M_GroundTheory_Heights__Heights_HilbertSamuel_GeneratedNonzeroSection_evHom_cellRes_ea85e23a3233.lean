-- Prove2me | Theorems.hex_53.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evHom_cellRes_ea85e23a3233
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evHom_cellRes_ea85e23a3233
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:05.491277+00:00
-- url     : https://prove2.me/theorems/53e9c35e-be6d-5ffe-b7a7-e50bc00f64e6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev Hom cell Res ea85e23a3233: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev Hom cell Res
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev Hom cell Res ea85e23a3233 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev Hom cell Res ea85e23a3233 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L258-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L258-L263

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}
variable (y)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evHom_cellRes_ea85e23a3233 {J I : ∀ k, Finset (ι k)} (hJI : ∀ k, J k ⊆ I k) (hI : NonzeroOn y I)
    (hJ : NonzeroOn y J) (x : LocalizedModule (KH.cellMon ℚ J) (MRingOver ℚ ι ⧸ KH.genIdeal y)) :
    evHom y I hI (KH.cellRes ℚ (MRingOver ℚ ι ⧸ KH.genIdeal y) J I x) = evHom y J hJ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«evHom_cellRes» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evHom_cellRes_ea85e23a3233
