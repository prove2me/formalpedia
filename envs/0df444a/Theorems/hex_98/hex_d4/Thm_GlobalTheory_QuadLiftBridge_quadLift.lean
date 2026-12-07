-- Prove2me | Theorems.hex_98.hex_d4.Thm_GlobalTheory_QuadLiftBridge_quadLift
-- name    : GlobalTheory.QuadLiftBridge.quadLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:01.6393+00:00
-- url     : https://prove2.me/theorems/98d44a42-587d-5c48-9fc6-5f4b474b7da1
-- title:
--   Quad Lift Bridge: quad Lift
-- statement:
--   The Quad Lift Bridge construction uses the quad Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/QuadLift.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/QuadLift.lean#L14-L23

import Mathlib
import Definitions.hex_a7.hex_a5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_35.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrimeStatement
import Definitions.hex_5a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelfStatement
import Definitions.hex_fe.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.Published
open GlobalTheory GlobalTheory.QuadLiftBridge

theorem GlobalTheory.QuadLiftBridge.quadLift : ArthurClozelStrongTC → JacquetShalikaRigidity → GlobalTheory.GalCut.QuadLift := by sorry
