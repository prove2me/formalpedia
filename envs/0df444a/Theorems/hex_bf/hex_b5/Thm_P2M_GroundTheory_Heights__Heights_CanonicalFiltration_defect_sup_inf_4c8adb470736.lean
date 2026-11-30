-- Prove2me | Theorems.hex_bf.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_defect_sup_inf_4c8adb470736
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_defect_sup_inf_4c8adb470736
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:57.632951+00:00
-- url     : https://prove2.me/theorems/bfb578bc-8006-5d79-9299-7145e76f7e78
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration defect sup inf 4c8adb470736: P2 M Ground Theory Heights  Heights Canonical Filtration defect sup inf 4c8adb470736
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration defect sup inf 4c8adb470736 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration defect sup inf 4c8adb470736 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L128-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L128-L136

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_defect_sup_inf_4c8adb470736 (hsub : DegreeSupInf.Statement) (s : ℝ) (A B : Submodule (𝓞 K) E.carrier) :
    (E.normDegree A - s * E.rank A) + (E.normDegree B - s * E.rank B) ≤
      (E.normDegree (A ⊔ B) - s * E.rank (A ⊔ B)) + (E.normDegree (A ⊓ B) - s * E.rank (A ⊓ B)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«defect_sup_inf» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_defect_sup_inf_4c8adb470736
