-- Prove2me | Theorems.hex_b4.hex_e0.Thm_GlobalTheory_GJReg_SpanLat_latInd_eq
-- name    : GlobalTheory.GJReg.SpanLat.latInd_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:24:42.610538+00:00
-- url     : https://prove2.me/theorems/b4e0ec10-c94f-50b1-9e0a-5998f2b2d426
-- title:
--   Span Lat: lat Ind eq
-- statement:
--   The Span Lat construction uses the lat Ind eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalSchwartzLatticeCombination.lean#L81-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalSchwartzLatticeCombination.lean#L81-L110

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_b7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLocallyConstantSupportStatement
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMatrixLeftFactorStatement
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletionStatement
import Definitions.hex_d6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepFunctionIndicatorSpanStatement
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNetIntegralMatricesStatement
import Definitions.hex_ec.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalSchwartzLatticeCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GJReg
open GlobalTheory.GJReg.SpanLat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.GJReg.SpanLat.latInd_eq {t s : k} (ht : t ∈ 𝒪[k]) (hs : s ∈ 𝒪[k]) {N : ℕ} {a : Matrix (Fin n) (Fin n) k}
    (ha : t ^ N • a ∈ intM k (Fin n) (Fin n)) {h : GL (Fin n) k} {A B C D : Matrix (Fin n) (Fin n) k}
    (hA : A ∈ intM k (Fin n) (Fin n)) (hB : B ∈ intM k (Fin n) (Fin n)) (hC : C ∈ intM k (Fin n) (Fin n))
    (hD : D ∈ intM k (Fin n) (Fin n)) (e1 : h.val = A * a + s • B) (e2 : a = C * h.val)
    (e3 : s • (1 : Matrix (Fin n) (Fin n) k) = D * h.val) (X : Matrix (Fin n) (Fin n) k) :
    latInd h X = if t ^ N • X ∈ intM k (Fin n) (Fin n) ∧
      ∃ A' B', A' ∈ intM k (Fin n) (Fin n) ∧ B' ∈ intM k (Fin n) (Fin n) ∧ X = A' * a + s • B' then 1 else 0 := by sorry
