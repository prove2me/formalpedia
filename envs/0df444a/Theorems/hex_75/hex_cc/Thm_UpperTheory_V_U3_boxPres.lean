-- Prove2me | Theorems.hex_75.hex_cc.Thm_UpperTheory_V_U3_boxPres
-- name    : UpperTheory.V.U3.boxPres
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:37:56.246376+00:00
-- url     : https://prove2.me/theorems/75cce187-c014-5b16-aef0-99985e0a5553
-- title:
--   U3: box Pres
-- statement:
--   The U3 construction uses the box Pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxPresOf.lean#L149-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxPresOf.lean#L149-L164

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_69.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxAbs
import Definitions.hex_ec.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxCount
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_06.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatLoc
import Definitions.hex_1c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_FinrankKerAdRepComplexConjSubOneEqBoxDef
import Definitions.hex_cb.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NotPrimeDvdRelIndexKerInducedUnitaryRep
import Definitions.hex_21.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsGaloisCyclotomicNegOneTrivialOnEtaPsi
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsFinitePlaceSetFactoringThroughGS
import Definitions.hex_15.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_InertiaLeNormalIffKerLeAndInertiaLe
import Definitions.hex_de.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDecompositionFieldFrobeniusData
import Definitions.hex_4e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GaloisGroupPhiCondition
import Definitions.hex_f8.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KillLoc
import Definitions.hex_a7.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLocallyConstantDOneEqCocycleOfTameInertia
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_d0.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxPresOf
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_5d.hex_2f.Thm_P2M_Formalism_MainNotions_N_Br___cont_43903f940a18

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3

theorem UpperTheory.V.U3.boxPres :
    CohInp → LemmaP → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) (U : D.ULoc) (B : Univ (BoxCond D.Kill D.ι D.ι_cont U (D.loc.It U))) (WB : WPres c.O ℤ (U.R ⧸ D.loc.It U)),
      IsLocPres U (D.loc.It U) WB → BoxPres B WB := by sorry
