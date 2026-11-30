-- Prove2me | Theorems.hex_9c.hex_de.Thm_GlobalTheory_ProdThetaConj_ConjPair_comp_form
-- name    : GlobalTheory.ProdThetaConj.ConjPair.comp_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:23:56.856903+00:00
-- url     : https://prove2.me/theorems/9cdea345-29d7-5ba8-9658-a8e973fd0411
-- title:
--   Conj Pair: comp form
-- statement:
--   The Conj Pair construction uses the comp form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LineDerivListCompForm.lean#L213-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LineDerivListCompForm.lean#L213-L232

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.ProdThetaConj
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
variable {D : D7} {N N' : ℕ} {s : ℂ →+* ℂ}

theorem GlobalTheory.ProdThetaConj.ConjPair.comp_form {g g' : ℂ → ℂ} (hg : Differentiable ℂ g) (hg' : Differentiable ℂ g')
    (hc : ∀ n, s (coef1 g n) = coef1 g' n) (ℓ ℓ' : VC D N N' →ₗ[ℂ] ℂ)
    (hℓ : ∀ k, s (ℓ (coordV D k)) = ℓ' (coordV D k)) :
    ConjPair D s (fun z => g (ℓ z)) (fun z => g' (ℓ' z)) := by sorry
