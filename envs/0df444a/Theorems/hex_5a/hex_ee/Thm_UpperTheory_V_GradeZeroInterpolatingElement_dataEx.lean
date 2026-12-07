-- Prove2me | Theorems.hex_5a.hex_ee.Thm_UpperTheory_V_GradeZeroInterpolatingElement_dataEx
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.dataEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:38.808224+00:00
-- url     : https://prove2.me/theorems/5aeecc26-3119-5e66-b8a9-bd806ec51c2f
-- title:
--   Grade Zero Interpolating Element: data Ex
-- statement:
--   The Grade Zero Interpolating Element construction uses the data Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/DataEx.lean#L366-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/DataEx.lean#L366-L449

import Definitions.hex_49.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_SymplecticGSp4
import Definitions.hex_eb.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_UnramifiedCocycleIsCoboundaryOfBernoulliUnit
import Definitions.hex_a6.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ReFrob
import Definitions.hex_67.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcXvan
import Definitions.hex_b5.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcPrimProd
import Definitions.hex_b1.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcOmDir
import Definitions.hex_c9.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDirVal
import Definitions.hex_05.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_Th1Facts
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PsiBar
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_8e.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostSb
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_e2.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsPrimitiveOddDirichletCharacterTwoPow
import Definitions.hex_d6.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsDirichletCharacterPrimeOfOrderOfDvd
import Definitions.hex_59.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TwoPowLtSqMulOfPrimitiveCharPowEqOne
import Definitions.hex_de.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsPrimitiveTwoPowTwistMul
import Definitions.hex_af.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DataEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.dataEx :
    X.CorX → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (h : Host) (t : ℕ), h.Big t → ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (e : ℕ), l ≠ 2 → 0 < e → e < t → ∀ ψ ∈ h.X c e, h.CaseII l e ψ ∨ h.CaseIII l e ψ → HasEnoughRootsOfUnity c.O (2 ^ h.nII l ψ) → HasEnoughRootsOfUnity c.O (2 ^ h.nIII l ψ) → ∃ D : Raw Ω c, D.Good ∧ Aut.OfCase D h e ψ := by sorry
