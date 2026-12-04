-- Prove2me | Theorems.hex_9b.hex_f4.Thm_UpperTheory_V_Loc_triLift
-- name    : UpperTheory.V.Loc.triLift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:10:00.288751+00:00
-- url     : https://prove2.me/theorems/9bf4173c-4b95-5c70-a96e-045e5e336efc
-- title:
--   Loc: tri Lift
-- statement:
--   The Loc construction uses the tri Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriLift.lean#L262-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriLift.lean#L262-L386

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_e8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDiag
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_16.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fDescAvg
import Definitions.hex_55.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTorusLiftToNilpotentThickening
import Definitions.hex_f5.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsUnipotentFromTorusCoords
import Definitions.hex_0d.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTorusCoordsOfUnipotent
import Definitions.hex_ef.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ContinuousUnitsInvOfContinuousCoeFiniteQpAlgebra
import Definitions.hex_2c.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsContinuousIsGamOfTorusCocycle
import Definitions.hex_05.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ConjugateRestrictionOpenNormal
import Definitions.hex_56.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCocycleExtensionOfConjugationInvariantRest
import Definitions.hex_c1.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemFiniteCocyclesIffRestrictSubgroupMem
import Definitions.hex_3a.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineTriangularIffOfCharData
import Definitions.hex_31.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCrystallineTriangularLiftOfMemFiniteCocycl
import Definitions.hex_a2.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineTriangularIffMemFiniteCocyclesOfCha
import Definitions.hex_39.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TorsionDatumFiniteCocyclesBaseChange
import Definitions.hex_f4.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TorsionDatumFiniteCocyclesCompare
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriLift
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
open UpperTheory.V.Loc.TriangularDeformation

theorem UpperTheory.V.Loc.triLift :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E] (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower O E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (B' : Type) [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [Algebra O B'] [Algebra ℤ_[l] B'] [IsScalarTower ℤ_[l] O B'] [IsScalarTower ℤ_[l] ℚ_[l] B'] [Algebra E B'] [IsScalarTower O E B'] [IsScalarTower ℚ_[l] E B'] (π' : B' →ₐ[E] E) (hπ' : ∀ a, π' a = 0 → IsNilpotent a) (p : B →ₐ[E] B'), Function.Surjective p → π'.comp p = π → ∀ u' : GQ l →* GG 3 B', D.InDtri (π' : B' →+* E) u' → ∃ u : GQ l →* GG 3 B, D.InDtri (π : B →+* E) u ∧ (GG.map (p : B →+* B')).comp u = u' := by sorry
