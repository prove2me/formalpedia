-- Prove2me | Theorems.hex_5d.hex_8a.Thm_UpperTheory_V_Ws_Pu_frobAbs_w
-- name    : UpperTheory.V.Ws.Pu.frobAbs_w
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:04:08.688566+00:00
-- url     : https://prove2.me/theorems/5d8ae9ce-e0d3-542f-8b1d-4eb496925493
-- title:
--   Pu: frob Abs w
-- statement:
--   The Pu construction uses the frob Abs w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/PosOfMulPosOfPos.lean#L60-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/PosOfMulPosOfPos.lean#L60-L99

import Definitions.hex_4e.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ArithmeticPointDecomposition
import Definitions.hex_93.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_LeKerPt
import Definitions.hex_af.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNormVEqPrimePowLeFinrank
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_4a.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_BlockDet
import Definitions.hex_22.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_SmallCont
import Definitions.hex_71.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_WtChar
import Definitions.hex_ad.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_FrobIn
import Definitions.hex_b7.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_PureDet
import Definitions.hex_2c.hex_a9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerTail
import Definitions.hex_70.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_PosOfMulPosOfPos
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.GalN.V
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC Formalism.MainNotions.N ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.Pu.frobAbs_w :
    ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ} (ι : PadicAlgCl l ≃+* ℂ) (ρ : G F Ω →* GL (Fin n) (PadicAlgCl l)) (w : HeightOneSpectrum (𝓞 F)) (b : Multiset ℂ), Af.FrobEig ι ρ w b → (∀ z ∈ b, ∀ z' ∈ b, ‖z‖ < (normV w : ℝ) * ‖z'‖) →
      ∀ A : ValuationSubring Ω, IsPlaceOver A w → ∀ p : ℕ, p.Prime → A.valuation (p : Ω) < 1 → ∀ (f : ℕ) (σ : G F Ω), 0 < f → IsFrob A (p ^ f) σ →
        ∀ x ∈ (W.mat ρ σ).charpoly.roots, ∀ y ∈ (W.mat ρ σ).charpoly.roots, y ≠ 0 → ‖ι x‖ < (p : ℝ) ^ f * ‖ι y‖ := by sorry
