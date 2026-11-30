-- Prove2me | Theorems.hex_d5.hex_5e.Thm_GlobalTheory_FockCompare_sum_kron_pos
-- name    : GlobalTheory.FockCompare.sum_kron_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:24:51.309917+00:00
-- url     : https://prove2.me/theorems/d55ec296-134f-5245-a97c-07788014b73d
-- title:
--   Fock Compare: sum kron pos
-- statement:
--   The Fock Compare construction uses the sum kron pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NegTraceSymplecticFormComplexStructurePos.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NegTraceSymplecticFormComplexStructurePos.lean#L12-L21

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_f8.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NegTraceSymplecticFormComplexStructurePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder Kronecker
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FockCompare.sum_kron_pos {m n : ℕ} {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (x : Matrix (Fin m) (Fin n) ℂ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, ∑ k, ∑ l, starRingEnd ℂ (x i j) * P i k * Q j l * x k l := by sorry
