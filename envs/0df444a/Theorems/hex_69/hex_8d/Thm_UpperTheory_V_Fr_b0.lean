-- Prove2me | Theorems.hex_69.hex_8d.Thm_UpperTheory_V_Fr_b0
-- name    : UpperTheory.V.Fr.b0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T22:59:11.682374+00:00
-- url     : https://prove2.me/theorems/698d4911-e2c1-59f1-8e0e-cfa6b5fe3ae4
-- title:
--   Fr: b0
-- statement:
--   The Fr construction uses the b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/RankLeOfCardLe.lean#L137-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/RankLeOfCardLe.lean#L137-L187

import Definitions.hex_ac.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusSplitPrimeDatum
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HthPlace
import Definitions.hex_bd.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HlayPlace
import Definitions.hex_83.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_Imports
import Definitions.hex_44.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CardClDual
import Definitions.hex_34.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_MuIff
import Definitions.hex_bf.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GalCharBasic
import Definitions.hex_05.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevChar
import Definitions.hex_ae.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullOnto
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_8c.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_RankLeOfCardLe
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Pr UpperTheory.V.Fr UpperTheory.V

theorem UpperTheory.V.Fr.b0 :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) l] (η : G ℚ Ω →* ℤˣ) (Ψ : G ℚ Ω →* Oˣ) (σ : G ℚ Ω) (B : ValuationSubring Ω) (M : ℕ) (Hb : Subgroup (G ℚ Ω)), Gen l η Ψ σ B M Hb → ∀ (H₀ : Subgroup (G ℚ Ω)) (w : ℕ), FrobeniusSplitPrimeDatum η M H₀ → FrobeniusWitnessPrime l η Ψ M w → ∃ C₀ : ℕ, ∀ m, GC.clRk l (Upl l Hb H₀ w m ⊓ η.ker ⊓ (barChar O Ψ).ker ⊓ (cycMod ℚ Ω l 1).ker) ≤ C₀ := by sorry
