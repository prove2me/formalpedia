-- Prove2me | Theorems.hex_be.hex_fe.Thm_GlobalTheory_MeasTupleEq_prod_one_sub
-- name    : GlobalTheory.MeasTupleEq.prod_one_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:54.162856+00:00
-- url     : https://prove2.me/theorems/befef0db-aad4-55de-804a-28d81044cd13
-- title:
--   Meas Tuple Eq: prod one sub
-- statement:
--   The Meas Tuple Eq construction uses the prod one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L64-L73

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

theorem GlobalTheory.MeasTupleEq.prod_one_sub {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 - (q ^ i)⁻¹)) * q ^ (∑ i ∈ Finset.range n, (i + 1)) =
      ∏ i ∈ Finset.range n, (q ^ (i + 1) - 1) := by sorry
