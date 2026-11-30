-- Prove2me | Theorems.hex_56.hex_cd.Thm_GlobalTheory_MeasTupleEq_eq_indexValue
-- name    : GlobalTheory.MeasTupleEq.eq_indexValue
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:48:00.345917+00:00
-- url     : https://prove2.me/theorems/56cdc168-7a99-561f-99e5-1eef8dcf8751
-- title:
--   Meas Tuple Eq: eq index Value
-- statement:
--   The Meas Tuple Eq construction uses the eq index Value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L81-L93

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

theorem GlobalTheory.MeasTupleEq.eq_indexValue {q : ℝ} (hq : 1 < q) (r d : ℕ) (C : ℝ)
    (h : C * (∏ i ∈ Finset.range r, (q ^ (i + 1) - 1)) * ∏ i ∈ Finset.range d, (q ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range (r + d), (q ^ (i + 1) - 1)) : C = indexValue q r d := by sorry
