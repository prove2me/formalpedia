-- Prove2me | Theorems.hex_90.hex_a3.Thm_GlobalTheory_RealLift_SteepHarm_monomial_facts
-- name    : GlobalTheory.RealLift.SteepHarm.monomial_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:36:55.320483+00:00
-- url     : https://prove2.me/theorems/90a31fb1-3287-513b-8656-edf76fd7ceda
-- title:
--   Steep Harm: monomial facts
-- statement:
--   The Steep Harm construction uses the monomial facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L139-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L139-L185

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.RealLift.SteepHarm.monomial_facts (P Q R S : ℕ) (x : ℚ) (μ : Ix R S → ℚ) (f : Pol P Q R S)
    (hf : GlobalTheory.RealLift.IsHarmVec x μ f) (α : (Ix P Q × Ix R S) →₀ ℕ) (hα : coeff α f ≠ 0) :
    (∀ i' : Fin P, ∑ k : Fin R, (α (.inl i', .inl k) : ℚ) - ∑ l : Fin S, (α (.inl i', .inr l) : ℚ) = x - cPair R S) ∧
    (∀ j' : Fin Q, ∑ l : Fin S, (α (.inr j', .inr l) : ℚ) - ∑ k : Fin R, (α (.inr j', .inl k) : ℚ) = x + cPair R S) ∧
    (∀ k : Fin R, ∑ i' : Fin P, (α (.inl i', .inl k) : ℚ) - ∑ j' : Fin Q, (α (.inr j', .inl k) : ℚ) = μ (.inl k) - cPair P Q) ∧
    (∀ l : Fin S, ∑ j' : Fin Q, (α (.inr j', .inr l) : ℚ) - ∑ i' : Fin P, (α (.inl i', .inr l) : ℚ) = μ (.inr l) + cPair P Q) := by sorry
