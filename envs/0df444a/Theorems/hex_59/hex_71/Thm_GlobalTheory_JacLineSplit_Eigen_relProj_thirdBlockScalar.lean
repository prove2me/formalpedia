-- Prove2me | Theorems.hex_59.hex_71.Thm_GlobalTheory_JacLineSplit_Eigen_relProj_thirdBlockScalar
-- name    : GlobalTheory.JacLineSplit.Eigen.relProj_thirdBlockScalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:15:30.608514+00:00
-- url     : https://prove2.me/theorems/5971aa02-a9a7-539c-a030-149ddb435491
-- title:
--   Eigen: rel Proj third Block Scalar
-- statement:
--   The Eigen construction uses the rel Proj third Block Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L299-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L299-L312

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LineCellScalars
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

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

theorem GlobalTheory.JacLineSplit.Eigen.relProj_thirdBlockScalar {N : ℕ} {γ : Type} [Fintype γ] [LinearOrder γ]
    {c : Fin 3 → γ → Type} [∀ j r, Fintype (c j r)] [∀ j r, DecidableEq (c j r)]
    (g : ∀ j, (Σ r, c j r) ≃ Fin (tripSizes 1 (N - 2) N j)) (y : kˣ) (j : Fin 3) (r : γ) :
    relProj k g ⟨thirdBlockScalar k N y, thirdBlockScalar_mem_relParab g y⟩ j r =
      Matrix.GeneralLinearGroup.scalar _ (if j = 2 then y else 1) := by sorry
