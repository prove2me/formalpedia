-- Prove2me | Theorems.hex_55.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lamDotX_permWeight_d952c85db57a
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lamDotX_permWeight_d952c85db57a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:18:57.584952+00:00
-- url     : https://prove2.me/theorems/557e133f-9d83-47d8-846d-b0540b99459e
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B block Permute lam Dot X perm Weight d952c85db57a: P2 M Ground Theory Heights  Heights Theorem B block Permute lam Dot X perm Weight d952c85db57a
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B block Permute lam Dot X perm Weight d952c85db57a construction uses the P2 M Ground Theory Heights  Heights Theorem B block Permute lam Dot X perm Weight d952c85db57a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PDegAntisym.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PDegAntisym.lean#L12-L16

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lamDotX_permWeight_d952c85db57a (d : IndexData) (w : Fin d.f → Equiv.Perm (Fin d.N))
    (u : Idx d → ℚ) :
    RestTerms.blockPermute d.f d.N w (lamDotX d (permWeight d w u)) = lamDotX d u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«blockPermute_lamDotX_permWeight» := P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lamDotX_permWeight_d952c85db57a
