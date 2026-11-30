-- Prove2me | Theorems.hex_6c.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_lt_iff_c9c578475d33
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_lt_iff_c9c578475d33
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:04.416781+00:00
-- url     : https://prove2.me/theorems/6c8fbbf6-a0b6-5d9c-872e-c762b800023f
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration rel Slope lt iff c9c578475d33: P2 M Ground Theory Heights  Heights Canonical Filtration rel Slope lt iff c9c578475d33
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration rel Slope lt iff c9c578475d33 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration rel Slope lt iff c9c578475d33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L150-L152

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_lt_iff_c9c578475d33 {F H : Submodule (𝓞 K) E.carrier} (h : E.rank F < E.rank H) (s : ℝ) :
    E.relSlope F H < s ↔ E.normDegree H - s * E.rank H < E.normDegree F - s * E.rank F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«relSlope_lt_iff» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_lt_iff_c9c578475d33
