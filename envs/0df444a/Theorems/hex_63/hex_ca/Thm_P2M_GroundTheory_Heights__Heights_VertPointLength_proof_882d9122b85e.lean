-- Prove2me | Theorems.hex_63.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_VertPointLength_proof_882d9122b85e
-- name    : P2M_GroundTheory_Heights__Heights_VertPointLength_proof_882d9122b85e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:34.793941+00:00
-- url     : https://prove2.me/theorems/63ca0075-6ddc-48f2-95b7-aa6762fa578e
-- title:
--   P2 M Ground Theory Heights  Heights Vert Point Length proof 882d9122b85e: P2 M Ground Theory Heights  Heights Vert Point Length proof 882d9122b85e
-- statement:
--   The P2 M Ground Theory Heights  Heights Vert Point Length proof 882d9122b85e construction uses the P2 M Ground Theory Heights  Heights Vert Point Length proof 882d9122b85e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointLength.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointLength.lean#L32-L41

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_aa.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MultAtPosOfMemDivSupp
import Definitions.hex_92.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointLength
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_VertPointLength_proof_882d9122b85e (hCh : VertPointChart.Statement)
    (hInj : VertPointInj.Statement) (hSurj : VertPointSurj.Statement)
    (hMC : VertPointMultChart.Statement) (hSQ : SectionQuotLocal.Statement) :
    VertPointLength.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VertPointLength».«proof» := P2M_GroundTheory_Heights__Heights_VertPointLength_proof_882d9122b85e
