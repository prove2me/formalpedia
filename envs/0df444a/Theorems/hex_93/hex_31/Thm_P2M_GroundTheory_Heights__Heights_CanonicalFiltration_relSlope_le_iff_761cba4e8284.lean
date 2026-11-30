-- Prove2me | Theorems.hex_93.hex_31.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_le_iff_761cba4e8284
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_le_iff_761cba4e8284
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:58.192368+00:00
-- url     : https://prove2.me/theorems/9331ee8c-e444-5159-b517-1f0f9cd695d5
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration rel Slope le iff 761cba4e8284: P2 M Ground Theory Heights  Heights Canonical Filtration rel Slope le iff 761cba4e8284
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration rel Slope le iff 761cba4e8284 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration rel Slope le iff 761cba4e8284 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L138-L142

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_le_iff_761cba4e8284 {F H : Submodule (𝓞 K) E.carrier} (h : E.rank F < E.rank H) (s : ℝ) :
    E.relSlope F H ≤ s ↔ E.normDegree H - s * E.rank H ≤ E.normDegree F - s * E.rank F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«relSlope_le_iff» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_le_iff_761cba4e8284
