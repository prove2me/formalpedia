-- Prove2me | Theorems.hex_53.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_isBlockAlternating_c160a44f29ac
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_isBlockAlternating_c160a44f29ac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:21:33.2184+00:00
-- url     : https://prove2.me/theorems/530d2c11-67f3-4479-ac6d-fd671c7cfa01
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B deg Poly is Block Alternating c160a44f29ac: P2 M Ground Theory Heights  Heights Theorem B deg Poly is Block Alternating c160a44f29ac
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B deg Poly is Block Alternating c160a44f29ac construction uses the P2 M Ground Theory Heights  Heights Theorem B deg Poly is Block Alternating c160a44f29ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PDelDividesDeg.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PDelDividesDeg.lean#L12-L20

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_4f.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDelDividesDeg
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
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_isBlockAlternating_c160a44f29ac (hAnti : DegAntisym.Statement) (hEval : DegPolyEval.Statement)
    (d : IndexData) : RestTerms.IsBlockAlternating d.f d.N (degPoly d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«degPoly_isBlockAlternating» := P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_isBlockAlternating_c160a44f29ac
