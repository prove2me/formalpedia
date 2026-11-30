-- Prove2me | Theorems.hex_61.hex_89.Thm_P2M_GlobalTheory_ThetaPar_Chord_wpF_neg__0ff3e67e69a1
-- name    : P2M_GlobalTheory_ThetaPar_Chord_wpF_neg__0ff3e67e69a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:20:53.455225+00:00
-- url     : https://prove2.me/theorems/61897b7d-4bca-4ef0-af50-3bd2190a2532
-- title:
--   P2 M Global Theory Theta Par Chord wp F neg  0ff3e67e69a1: P2 M Global Theory Theta Par Chord wp F neg  0ff3e67e69a1
-- statement:
--   The P2 M Global Theory Theta Par Chord wp F neg  0ff3e67e69a1 construction uses the P2 M Global Theory Theta Par Chord wp F neg  0ff3e67e69a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicModelChordLawSumAndDifference.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicModelChordLawSumAndDifference.lean#L88-L91

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassCurvePointOfLatticeAddOfGeneric
import Definitions.hex_79.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelChordLawSumAndDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar GlobalTheory.ThetaPar.Chord
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_ThetaPar_Chord_wpF_neg__0ff3e67e69a1 {Λ : AddSubgroup ℂ} (h : GlobalTheory.EvenTheta.IsLat Λ) (z : ℂ) :
    wpF Λ (-z) = wpF Λ z := by sorry

alias «GlobalTheory».«ThetaPar».«Chord».«wpF_neg'» := P2M_GlobalTheory_ThetaPar_Chord_wpF_neg__0ff3e67e69a1
