-- Prove2me | Theorems.hex_d2.hex_63.Thm_GlobalTheory_RealLift_SteepHarm_coeff_diag
-- name    : GlobalTheory.RealLift.SteepHarm.coeff_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:49:05.479518+00:00
-- url     : https://prove2.me/theorems/d263508e-6289-5913-83d2-e98401a8ed2b
-- title:
--   Steep Harm: coeff diag
-- statement:
--   The Steep Harm construction uses the coeff diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L116-L127

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.SteepHarm

theorem GlobalTheory.RealLift.SteepHarm.coeff_diag {σ : Type} (L : Module.End ℂ (MvPolynomial σ ℂ)) (g : (σ →₀ ℕ) → ℂ)
    (hL : ∀ α, L (monomial α 1) = g α • monomial α 1) (f : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    coeff α (L f) = g α * coeff α f := by sorry
