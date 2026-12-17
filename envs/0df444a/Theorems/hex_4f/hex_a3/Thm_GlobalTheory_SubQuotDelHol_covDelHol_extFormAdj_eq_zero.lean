-- Prove2me | Theorems.hex_4f.hex_a3.Thm_GlobalTheory_SubQuotDelHol_covDelHol_extFormAdj_eq_zero
-- name    : GlobalTheory.SubQuotDelHol.covDelHol_extFormAdj_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:20:35.513358+00:00
-- url     : https://prove2.me/theorems/4fa3fa5b-1e95-5d1a-9f8f-c57e74b8af49
-- title:
--   Sub Quot Del Hol: cov Del Hol ext Form Adj eq zero
-- statement:
--   The Sub Quot Del Hol construction uses the cov Del Hol ext Form Adj eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovDelHolExtensionZero.lean#L39-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovDelHolExtensionZero.lean#L39-L74

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CurvSubQuotTautPairGram
import Definitions.hex_73.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDerivChernConnectionInverseSymmetricG
import Definitions.hex_3f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovDelHolExtensionZero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubQuotDelHol
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
variable {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.SubQuotDelHol.covDelHol_extFormAdj_eq_zero {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V}
    (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U) (ξ₁ ξ₂ : V) :
    covDelHol (gramS H) (gramQ H) (extFormAdj H) z ξ₁ ξ₂ = 0 := by sorry
