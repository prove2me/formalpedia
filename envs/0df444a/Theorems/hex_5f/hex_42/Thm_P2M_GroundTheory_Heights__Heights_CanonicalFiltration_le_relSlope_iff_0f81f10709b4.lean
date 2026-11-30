-- Prove2me | Theorems.hex_5f.hex_42.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_relSlope_iff_0f81f10709b4
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_relSlope_iff_0f81f10709b4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:19.500438+00:00
-- url     : https://prove2.me/theorems/5f424d50-1f87-5af3-b313-bc2cf4c8a215
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration le rel Slope iff 0f81f10709b4: P2 M Ground Theory Heights  Heights Canonical Filtration le rel Slope iff 0f81f10709b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration le rel Slope iff 0f81f10709b4 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration le rel Slope iff 0f81f10709b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L144-L148

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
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
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_relSlope_iff_0f81f10709b4 {F H : Submodule (𝓞 K) E.carrier} (h : E.rank F < E.rank H) (s : ℝ) :
    s ≤ E.relSlope F H ↔ E.normDegree F - s * E.rank F ≤ E.normDegree H - s * E.rank H := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«le_relSlope_iff» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_relSlope_iff_0f81f10709b4
