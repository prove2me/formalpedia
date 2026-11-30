-- Prove2me | Theorems.hex_5e.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_proof_b6047b2faab2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_proof_b6047b2faab2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:44:48.263+00:00
-- url     : https://prove2.me/theorems/5e106166-836c-46bf-a532-32b47f280355
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Curve Restr proof b6047b2faab2: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Curve Restr proof b6047b2faab2
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Curve Restr proof b6047b2faab2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Curve Restr proof b6047b2faab2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitCurveRestr.lean#L268-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitCurveRestr.lean#L268-L289

import Mathlib
import Definitions.hex_ae.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitCurveRestrSt
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_91.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMemSupport
import Definitions.hex_70.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitCurveRestr
import Theorems.hex_e4.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechZerothCohomologySections_proof_666dbd5f83b0
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open CycleSplit.Curve.Restr

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_proof_b6047b2faab2 (hSC : SurjectiveClosed.Statement.{u, w})
    (hRQ : PrimeFiltration.RestrictQuot.Statement.{u, w}) : CycleSplit.Curve.Restr.Statement.{u, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«Curve».«Restr».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_proof_b6047b2faab2
