-- Prove2me | Theorems.hex_90.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_mConeMap_homog_c92820da27dc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_mConeMap_homog_c92820da27dc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:12.166801+00:00
-- url     : https://prove2.me/theorems/90ad2963-83be-583e-89f9-c6b133b8aa1a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn m Cone Map homog c92820da27dc: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn m Cone Map homo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn m Cone Map homog c92820da27dc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn m Cone Map homog c92820da27dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L136-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L136-L143

import Mathlib
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockPointNorm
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_mConeMap_homog_c92820da27dc (y : (Σ k, ι k) → Ω) {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) :
    mConeMap y f = (∏ k, (X k : MvPolynomial K Ω) ^ a k) * C (aeval y f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockPointNorm».«pn_mConeMap_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_mConeMap_homog_c92820da27dc
