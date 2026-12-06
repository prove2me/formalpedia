-- Prove2me | Theorems.hex_67.hex_ee.Thm_GlobalTheory_JacLineSplit_Eigen_cellScalar_positionThree_pair
-- name    : GlobalTheory.JacLineSplit.Eigen.cellScalar_positionThree_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:14:15.034099+00:00
-- url     : https://prove2.me/theorems/67eec9ee-81ca-500c-aaef-9a28ecebdb8a
-- title:
--   Eigen: cell Scalar position Three pair
-- statement:
--   The Eigen construction uses the cell Scalar position Three pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L318-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L318-L389

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LineCellScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.JacLineSplit GlobalTheory.JacLineSplit.Eigen
open GlobalTheory.LeviBlockExponentLocal GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.JacLineSplit.Eigen.cellScalar_positionThree_pair {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (a a' : ℕ) (χ : Fin 2 → kˣ →* ℂˣ)
    (b : SizeMatrix (fun j : Fin 2 => Fin (![a, a'] j))
      (fun j : Fin 3 => Fin (tripSizes 1 (a + a' - 2) (a + a') j)))
    (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Fin (![a, a'] i))
    (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Fin (tripSizes 1 (a + a' - 2) (a + a') j)) (y : kˣ) (i : Fin 2)
    (h : 2 ≤ a + a') (hi : b.1 i 2 = 1) :
    ((cellScalar f g (pairChar k ![a, a'] χ) ⟨thirdBlockScalar k (a + a') y, thirdBlockScalar_mem_relParab g y⟩ : ℂˣ) : ℂ) =
      (χ i y : ℂ) * (absPow k ((((![a, a'] i : ℕ) : ℂ) - 1) / 2) y : ℂ) := by sorry
