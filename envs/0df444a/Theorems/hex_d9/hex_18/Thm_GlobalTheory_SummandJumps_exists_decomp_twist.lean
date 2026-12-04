-- Prove2me | Theorems.hex_d9.hex_18.Thm_GlobalTheory_SummandJumps_exists_decomp_twist
-- name    : GlobalTheory.SummandJumps.exists_decomp_twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:14.791548+00:00
-- url     : https://prove2.me/theorems/d9186cff-b1d5-5541-8c08-f9484e6fe608
-- title:
--   Summand Jumps: exists decomp twist
-- statement:
--   The Summand Jumps construction uses the exists decomp twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineSummandAndDualFromInverseCharacterTwi.lean#L124-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineSummandAndDualFromInverseCharacterTwi.lean#L124-L165

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsOfConjugatesMem
import Definitions.hex_60.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysIffOfTwist
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBcrisBasicTheoremsProofStatement
import Definitions.hex_81.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAddStatement
import Definitions.hex_07.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZpowCrysDRJumpStatement
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NegCycPowerBlockCrysDeRhamJumpsStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsU
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensionalStatement
import Definitions.hex_0d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSummandAndDualFromInverseCharacterTwi
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SummandJumps

theorem GlobalTheory.SummandJumps.exists_decomp_twist {O L Γ : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [Field L] [Group Γ]
    (ψ : O →+* L) (hψ : Function.Injective ψ) {n r t : ℕ}
    (σ : Γ →* GL (Fin n) O) (ρ : Γ →* GL (Fin r) O) (χ : ℕ → (Γ →* Oˣ)) (ε : Γ →* Oˣ)
    (key : ∀ c : ℕ, c < t → χ (c + 1) * (χ 1)⁻¹ = ε ^ (-(c : ℤ)))
    (hd : ∃ e, GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.IsDecomp (t := t) σ ρ χ e) :
    ∃ e' : (Fin n → L) ≃ₗ[L] ((Fin r → L) × (Fin t → L)), ∀ g u,
      e' (((twistM ((Units.coeHom _).comp σ) (χ 1)⁻¹ g).map ψ).mulVec u) =
        (((twistM ((Units.coeHom _).comp ρ) (χ 1)⁻¹ g).map ψ).mulVec (e' u).1,
          fun c : Fin t => (((Units.map (ψ : O →* L) (ε g))⁻¹ ^ (c : ℕ) : Lˣ) : L) * (e' u).2 c) := by sorry
