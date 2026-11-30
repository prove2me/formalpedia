-- Prove2me | Theorems.hex_59.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lineClass_permWeight_a113fe72580c
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lineClass_permWeight_a113fe72580c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:43:00.9495+00:00
-- url     : https://prove2.me/theorems/596d0f98-3545-5a88-ad30-2191227cba8d
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B block Permute line Class perm Weight a113fe72580c: P2 M Ground Theory Heights  Heights Theorem B block Permute line Class perm Weight a113fe72580c
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B block Permute line Class perm Weight a113fe72580c construction uses the P2 M Ground Theory Heights  Heights Theorem B block Permute line Class perm Weight a113fe72580c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PDegAntisym.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PDegAntisym.lean#L18-L21

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_77.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDegAntisym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lineClass_permWeight_a113fe72580c (d : IndexData) (w : Fin d.f → Equiv.Perm (Fin d.N))
    (u : Idx d → ℚ) :
    RestTerms.blockPermute d.f d.N w (lineClass d (permWeight d w u)) = lineClass d u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«blockPermute_lineClass_permWeight» := P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lineClass_permWeight_a113fe72580c
