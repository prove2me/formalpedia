-- Prove2me | Theorems.hex_b7.hex_09.Thm_GlobalTheory_GalOne_PhaseAt_inner_of_int
-- name    : GlobalTheory.GalOne.PhaseAt.inner_of_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:04.670052+00:00
-- url     : https://prove2.me/theorems/b709ea00-e3d5-565b-8c93-66e93a56e027
-- title:
--   Phase At: inner of int
-- statement:
--   The Phase At construction uses the inner of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorEighth.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorEighth.lean#L18-L39

import Mathlib
import Definitions.hex_d0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrAtEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_77.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionFirst
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_45.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingConjugateOscillatorFirst
import Definitions.hex_5d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFockVacuumProperties
import Definitions.hex_f8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingConjugateOscillatorEighth
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GalOne GlobalTheory.GalOne.PhaseAt
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV

theorem GlobalTheory.GalOne.PhaseAt.inner_of_int {K : Type} [Field K] [StarRing K] {I : Type} [Fintype I] {n : ℕ} (lam : I → DomWeight n) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (σ : K →+* ℂ) (c₁ : VV K lam →ₛₗ[σ] W)
    (pr : VV K lam →ₗ⋆[K] VV K lam →ₗ[K] K)
    (hp : ∀ a a', inner ℂ (c₁ (bVV K lam a)) (c₁ (bVV K lam a')) = σ (pr (bVV K lam a) (bVV K lam a')))
    (u v : VV K lam) (P : MvPolynomial (I × Fin n × Fin n) ℤ) (hP : (u : Pol K I n) = map (Int.castRingHom K) P) :
    inner ℂ (c₁ u) (c₁ v) = σ (pr u v) := by sorry
