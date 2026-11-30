-- Prove2me | Theorems.hex_86.hex_20.Thm_GlobalTheory_FieldExtHeight_height_comap_le_one
-- name    : GlobalTheory.FieldExtHeight.height_comap_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:59:00.018573+00:00
-- url     : https://prove2.me/theorems/86203089-d09d-4a6a-b2c6-295ba02f8fa1
-- title:
--   Field Ext Height: height comap le one
-- statement:
--   The Field Ext Height construction uses the height comap le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightEqOfMemMinimalPrimesMap.lean#L49-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightEqOfMemMinimalPrimesMap.lean#L49-L90

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMaximalLePrimeAddDim
import Definitions.hex_08.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightEqOfMemMinimalPrimesMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldExtHeight
open ReciprocityTheory.CA TensorProduct

theorem GlobalTheory.FieldExtHeight.height_comap_le_one {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S] [IsDomain A]
    (π : R →+* A) (ψ : S →+* B) (ι : A →+* B) (hπ : Function.Surjective π)
    (hψ : Function.Surjective ψ) (hcomm : ψ.comp (algebraMap R S) = ι.comp π)
    (hker : RingHom.ker ψ = (RingHom.ker π).map (algebraMap R S))
    (hCM : ∀ (𝔔 : Ideal S) [𝔔.IsPrime], IsCM (Localization.AtPrime 𝔔))
    (P Q : Ideal B) (f : B) (hP : P ∈ minimalPrimes B)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) : (Q.comap ι).height ≤ 1 := by sorry
