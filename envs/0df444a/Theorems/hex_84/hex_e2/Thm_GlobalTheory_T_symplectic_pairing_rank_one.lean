-- Prove2me | Theorems.hex_84.hex_e2.Thm_GlobalTheory_T_symplectic_pairing_rank_one
-- name    : GlobalTheory.T.symplectic_pairing_rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:11:28.879889+00:00
-- url     : https://prove2.me/theorems/84e2394e-e7f2-5df0-8165-9a2d78ab19b5
-- title:
--   T: symplectic pairing rank one
-- statement:
--   The T construction uses the symplectic pairing rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticPairingRankOneStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticPairingRankOneStatement.lean#L13-L14

import Mathlib
import Definitions.hex_00.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairingRankOne
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ca.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairingRankOneStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symplectic_pairing_rank_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r s r' s' : ℕ), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ (ξ : Fin n → E) (y : Fin n → AE F E), symp (cA σ) (-1) (incM F X.J) (incM F W.J) (Matrix.vecMulVec (incV F ξ) (incV F H'.y)) (Matrix.vecMulVec y (incV F H'.x)) = Algebra.trace (AF F) (AE F E) (∑ i, incV F ξ i * (incM F X.J *ᵥ fun k => cA σ (y k)) i) := by sorry
