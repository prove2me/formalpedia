-- Prove2me | Theorems.hex_58.hex_ae.Thm_GlobalTheory_DefDblCompact_offDiag_eq_zero
-- name    : GlobalTheory.DefDblCompact.offDiag_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:15:21.105211+00:00
-- url     : https://prove2.me/theorems/58ae45e8-3a6f-5271-bcc1-66849fd6c3be
-- title:
--   Def Dbl Compact: off Diag eq zero
-- statement:
--   The Def Dbl Compact construction uses the off Diag eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactDoublingProductDecomp.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactDoublingProductDecomp.lean#L12-L35

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_7b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactDoublingProductDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
open GlobalTheory GlobalTheory.DefDblCompact

theorem GlobalTheory.DefDblCompact.offDiag_eq_zero {n : ℕ} {M : Matrix (Fin (n + n)) (Fin (n + n)) ℂ} {θ : Matrix (Fin n) (Fin n) ℂ}
    (hθ : θ = 1 ∨ θ = -1) (h : Commute M (blkMat finSumFinEquiv θ (-θ))) (a b : Fin n) :
    M (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr b)) = 0 ∧
      M (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inl b)) = 0 := by sorry
