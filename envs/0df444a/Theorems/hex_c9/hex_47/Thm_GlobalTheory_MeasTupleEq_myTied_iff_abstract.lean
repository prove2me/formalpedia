-- Prove2me | Theorems.hex_c9.hex_47.Thm_GlobalTheory_MeasTupleEq_myTied_iff_abstract
-- name    : GlobalTheory.MeasTupleEq.myTied_iff_abstract
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:50:23.881451+00:00
-- url     : https://prove2.me/theorems/c947d505-1f21-5fab-8667-8830bd154e53
-- title:
--   Meas Tuple Eq: my Tied iff abstract
-- statement:
--   The Meas Tuple Eq construction uses the my Tied iff abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L132-L134

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples Formalism.UG.P
open GlobalTheory GlobalTheory.MeasTupleEq
variable {D : D7} {X : ThetaX D}

theorem GlobalTheory.MeasTupleEq.myTied_iff_abstract (X : ThetaX D) (Z : DivX D) : ThetaDivisorCompatibility X Z ↔ MeasFactorAbstract X Z := by sorry
