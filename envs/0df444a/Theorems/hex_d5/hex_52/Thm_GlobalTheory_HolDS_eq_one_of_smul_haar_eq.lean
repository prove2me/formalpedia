-- Prove2me | Theorems.hex_d5.hex_52.Thm_GlobalTheory_HolDS_eq_one_of_smul_haar_eq
-- name    : GlobalTheory.HolDS.eq_one_of_smul_haar_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:13:21.654851+00:00
-- url     : https://prove2.me/theorems/d552c3b6-6a4b-4b63-b819-6f5a9c57c7d2
-- title:
--   Hol DS: eq one of smul haar eq
-- statement:
--   The Hol DS construction uses the eq one of smul haar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOneOfSmulHaarEq.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOneOfSmulHaarEq.lean#L11-L21

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_62.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlockOrdFinSumFinEquiv
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HolDS

theorem GlobalTheory.HolDS.eq_one_of_smul_haar_eq {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] [LocallyCompactSpace H] (ν : Measure H) [ν.IsHaarMeasure] {c : NNReal} (h : c • ν = ν) :
    c = 1 := by sorry
