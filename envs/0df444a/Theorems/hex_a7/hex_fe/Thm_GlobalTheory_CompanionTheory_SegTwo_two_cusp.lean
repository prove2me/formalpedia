-- Prove2me | Theorems.hex_a7.hex_fe.Thm_GlobalTheory_CompanionTheory_SegTwo_two_cusp
-- name    : GlobalTheory.CompanionTheory.SegTwo.two_cusp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:17:35.049583+00:00
-- url     : https://prove2.me/theorems/a7fedb20-4c43-5602-892e-14f71991a45a
-- title:
--   Seg Two: two cusp
-- statement:
--   The Seg Two construction uses the two cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentLengthTwoIrreducibleSub.lean#L70-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentLengthTwoIrreducibleSub.lean#L70-L99

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfJhMultNeZero
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_83.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProduct
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutation
import Definitions.hex_07.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwo
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeMatrixPermutationEquivsExist
import Definitions.hex_74.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToQuotEqZeroIff
import Definitions.hex_1e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoIrreducibleSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.SegTwo.two_cusp (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {n N : ℕ} (hn : 0 < n)
    (c : Fin 2 → IrrCl (GL (Fin n) k)) (hc : ∀ a, (clx c a).IsCusp) (hinj : Function.Injective (clx c))
    (hd : ∑ a, (clx c a).1 = N) (hred : ¬ (prodIrr (clx c) hd).IsIrreducible) :
    ∃ S : Subrepresentation (prodIrr (clx c) hd), S.toRepresentation.IsIrreducible ∧
      (∀ S' : Subrepresentation (prodIrr (clx c) hd), S'.toRepresentation.IsIrreducible → S' = S) ∧
      Nonempty ((jac (stdBlocks (fun a => (clx c a).1) hd) S.toRepresentation).Equiv
        (piTensor fun a => (clx c a).rep)) := by sorry
