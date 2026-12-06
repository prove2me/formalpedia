-- Prove2me | Theorems.hex_84.hex_7b.Thm_GlobalTheory_ProductJets_algLe_iteratedFDeriv_prod
-- name    : GlobalTheory.ProductJets.algLe_iteratedFDeriv_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:23:25.461563+00:00
-- url     : https://prove2.me/theorems/847b862f-4209-5cb3-88be-6c09632618c8
-- title:
--   Product Jets: alg Le iterated FDeriv prod
-- statement:
--   The Product Jets construction uses the alg Le iterated FDeriv prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JetsTorsionTranslatesCmThetaProduct.lean#L102-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JetsTorsionTranslatesCmThetaProduct.lean#L102-L156

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBoundStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_78.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProduct
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ProductJets
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}

theorem GlobalTheory.ProductJets.algLe_iteratedFDeriv_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℕ}
    (l : Fin r → V →L[ℂ] ℂ) {A : ℝ} (n : ℕ) :
    ∀ (g : Fin r → ℂ → ℂ) (t : Fin r → ℝ), (∀ j, Differentiable ℂ (g j)) →
      (∀ j k, AlgLe lam (iteratedDeriv k (g j) 0) (t j * A ^ k)) → 0 ≤ A →
      ∀ v : Fin n → V, (∀ i j, AlgLe lam (l j (v i)) 1) →
      AlgLe lam (iteratedFDeriv ℂ n (fun z => ∏ j, g j (l j z)) 0 v) ((∏ j, t j) * A ^ n) := by sorry
