-- Prove2me | Theorems.hex_da.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_normDegree_sup_inf_3bcc7279bdfa
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_normDegree_sup_inf_3bcc7279bdfa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:33:45.73479+00:00
-- url     : https://prove2.me/theorems/dacf344e-bd61-5097-ba90-2ae5150a2a19
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration norm Degree sup inf 3bcc7279bdfa: P2 M Ground Theory Heights  Heights Canonical Filtration norm Degree sup inf 3bcc7279bdfa
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration norm Degree sup inf 3bcc7279bdfa construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration norm Degree sup inf 3bcc7279bdfa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L121-L126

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_normDegree_sup_inf_3bcc7279bdfa (hsub : DegreeSupInf.Statement) (A B : Submodule (𝓞 K) E.carrier) :
    E.normDegree A + E.normDegree B ≤ E.normDegree (A ⊔ B) + E.normDegree (A ⊓ B) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«normDegree_sup_inf» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_normDegree_sup_inf_3bcc7279bdfa
