-- Prove2me | Theorems.hex_bc.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_mem_chartLat_new_0df0a9957f4a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_mem_chartLat_new_0df0a9957f4a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:11.557708+00:00
-- url     : https://prove2.me/theorems/bc08ac45-fb1b-5a28-bcc9-343e330fe54c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm mem chart Lat new 0df0a9957f4a: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm mem chart Lat new 0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm mem chart Lat new 0df0a9957f4a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm mem chart Lat new 0df0a9957f4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L240-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L240-L258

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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_mem_chartLat_new_0df0a9957f4a {y : (Σ k, ι k) → Ω} {a : K → ℤ} {m N q : ℕ} {v : Fin N → Ω}
    (hv : ∀ j, v j ∈ chartLat y a m) {F : MRing (addIdx ι N)} (hF : IsMultiHomog F (blockDeg (none : Option K) q)) :
    aeval (addBlock y v) F ∈ chartLat y a (m * q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockPointNorm».«mem_chartLat_new» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_mem_chartLat_new_0df0a9957f4a
