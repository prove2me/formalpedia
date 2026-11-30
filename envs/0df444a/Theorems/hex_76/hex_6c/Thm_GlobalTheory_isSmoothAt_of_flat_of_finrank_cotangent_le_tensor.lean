-- Prove2me | Theorems.hex_76.hex_6c.Thm_GlobalTheory_isSmoothAt_of_flat_of_finrank_cotangent_le_tensor
-- name    : GlobalTheory.isSmoothAt_of_flat_of_finrank_cotangent_le_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T15:43:24.901364+00:00
-- url     : https://prove2.me/theorems/766c20b6-0dca-4886-a52d-79dc3bee4fdf
-- title:
--   Global Theory: is Smooth At of flat of finrank cotangent le tensor
-- statement:
--   The Global Theory construction uses the is Smooth At of flat of finrank cotangent le tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpanFinrankMaximalIdealLeNcardOfLeSupSq.lean#L599-L611
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpanFinrankMaximalIdealLeNcardOfLeSupSq.lean#L599-L611

import Mathlib
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing
open GlobalTheory
universe u
variable (V K : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [PerfectField (ResidueField V)] [Field K] [Algebra V K] [IsFractionRing V K]
  {A : Type u} [CommRing A] [Algebra V A] [Algebra.FiniteType V A] [Module.Flat V A]

theorem GlobalTheory.isSmoothAt_of_flat_of_finrank_cotangent_le_tensor (k : Type*) [Field k] [Algebra V k]
    (hk : Function.Surjective (algebraMap V k)) {d : ℕ}
    (hd : ∀ p ∈ minimalPrimes (K ⊗[V] A), ringKrullDim ((K ⊗[V] A) ⧸ p) = d)
    (x : Ideal (k ⊗[V] A)) [x.IsMaximal]
    (hx : Module.finrank ((k ⊗[V] A) ⧸ x) x.Cotangent ≤ d) :
    Algebra.IsSmoothAt V
        (x.comap (Algebra.TensorProduct.includeRight : A →ₐ[V] k ⊗[V] A).toRingHom) ∧
      (∃ f ∉ x.comap (Algebra.TensorProduct.includeRight : A →ₐ[V] k ⊗[V] A).toRingHom,
        Algebra.IsStandardSmoothOfRelativeDimension d V (Localization.Away f)) ∧
      IsRegularLocalRing (Localization.AtPrime x) ∧ ringKrullDim (Localization.AtPrime x) = d ∧
      Module.finrank ((k ⊗[V] A) ⧸ x) x.Cotangent = d := by sorry
