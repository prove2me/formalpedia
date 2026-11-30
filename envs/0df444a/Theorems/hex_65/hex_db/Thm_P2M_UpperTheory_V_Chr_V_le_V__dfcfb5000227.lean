-- Prove2me | Theorems.hex_65.hex_db.Thm_P2M_UpperTheory_V_Chr_V_le_V__dfcfb5000227
-- name    : P2M_UpperTheory_V_Chr_V_le_V__dfcfb5000227
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:25.338137+00:00
-- url     : https://prove2.me/theorems/65db9768-f11e-537e-bf0a-3e49da3f040a
-- title:
--   P2 M Upper Theory V Chr V le V  dfcfb5000227: P2 M Upper Theory V Chr V le V  dfcfb5000227
-- statement:
--   The P2 M Upper Theory V Chr V le V  dfcfb5000227 construction uses the P2 M Upper Theory V Chr V le V  dfcfb5000227 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/ReductionToDirichletCharAnyLevelOfLe.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/ReductionToDirichletCharAnyLevelOfLe.lean#L71-L77

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevGal
import Definitions.hex_42.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_AbLevel
import Definitions.hex_bb.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LayerLevel
import Definitions.hex_2d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_H0LocalCardBoundedOfClsKerLeKer
import Definitions.hex_5d.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_EigV
import Definitions.hex_6c.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PartModel
import Definitions.hex_bc.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SignLe
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_VLe
import Definitions.hex_b6.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RelIndexInfDvd
import Definitions.hex_93.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LiftGens
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_FactLeLog
import Definitions.hex_e2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SumBack
import Definitions.hex_59.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaAbsTop
import Definitions.hex_80.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_FactorGS
import Definitions.hex_66.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ExistsNumberFieldIsAbFieldFinrankEqDeg
import Definitions.hex_3b.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_layerex
import Definitions.hex_6b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AbelianFieldHasMuIffExistsPrimitiveRoot
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_78.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ReductionToDirichletCharAnyLevelOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
open UpperTheory UpperTheory.V UpperTheory.V.Chr
variable (E : Type) [Field E] [NumberField E] [IsCMField E] {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ}
  {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {Ω' : Type} [Field Ω'] [Algebra E Ω'] [IsAlgClosure E Ω'] (D : LData E Ω' l)
  (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]

theorem P2M_UpperTheory_V_Chr_V_le_V__dfcfb5000227 {s e : ℕ} (he : e ≠ 0) {χ : DirichletCharacter O N} (h : χ ∈ evenSet O H s) {N' : ℕ} (hN : N' ≠ 0) :
    V l e (dirG ℚ Ω χ) ≤ V' l N' e (dirG ℚ Ω χ) + ((N'.primeFactors.card * H.index.factorization l : ℕ) : ℕ∞) * eO l O ∧
    (¬ l ∣ H.index → V l e (dirG ℚ Ω χ) = V' l N' e (dirG ℚ Ω χ)) := by sorry

alias «UpperTheory».«V».«Chr».«V_le_V'» := P2M_UpperTheory_V_Chr_V_le_V__dfcfb5000227
