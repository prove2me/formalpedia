-- Prove2me | Theorems.hex_b7.hex_1c.Thm_GlobalTheory_MeasTupleEq_myTied_not_measTupleTied
-- name    : GlobalTheory.MeasTupleEq.myTied_not_measTupleTied
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:50:26.675136+00:00
-- url     : https://prove2.me/theorems/b71c8b91-eeb8-5fb1-8661-3f1b24d12705
-- title:
--   Meas Tuple Eq: my Tied not meas Tuple Tied
-- statement:
--   The Meas Tuple Eq construction uses the my Tied not meas Tuple Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L178-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L178-L188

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

theorem GlobalTheory.MeasTupleEq.myTied_not_measTupleTied (T : ThetaTied D X) (Z : DivX D) {μ : D.what₂.Tup} (hμ : (ramPlaces T μ).Nonempty) :
    ∃ (X' : ThetaX D) (T' : ThetaTied D X') (Z' : DivX D), Z'.Qp = Z.Qp ∧ (∀ ν, ramPlaces T' ν = ramPlaces T ν) ∧
      (∀ ν j, X'.mY ν j = 1) ∧ ThetaDivisorCompatibility X' Z' ∧ ¬ PlacesTied T' Z' ∧ ¬ MeasFactor T' ∧
      ¬ MeasTupleTied T' Z' := by sorry
