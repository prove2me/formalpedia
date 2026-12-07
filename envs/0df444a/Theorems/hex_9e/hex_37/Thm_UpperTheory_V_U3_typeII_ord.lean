-- Prove2me | Theorems.hex_9e.hex_37.Thm_UpperTheory_V_U3_typeII_ord
-- name    : UpperTheory.V.U3.typeII_ord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:38:50.145079+00:00
-- url     : https://prove2.me/theorems/9e379519-0b5d-5ac3-b927-5d1a8dd805c8
-- title:
--   U3: type II ord
-- statement:
--   The U3 construction uses the type II ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ClsEqOne.lean#L79-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ClsEqOne.lean#L79-L216

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_04.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CoboundaryLemmaNoColumn
import Definitions.hex_8e.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtInertiaAway
import Definitions.hex_18.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtIneL
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_fa.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MemGalOfQuadraticOfFixesDiscrRootsOfUnity
import Definitions.hex_dd.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsIsDiagOnOfIsDiagOnInfKerSign
import Definitions.hex_2c.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DiagonalOnSubgroupOfConjugate
import Definitions.hex_65.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsIsFlagOnOfEigenvectorNormalSubgroup
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_37.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_DecCyc
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_18.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ClsEqOne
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

theorem UpperTheory.V.U3.typeII_ord :
    CohInp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ {r : G ℚ Ω →* GG 3 (PadicAlgCl l)} (_ : D.IsPt U g₁ r),
      TypeII D.η r → ∀ W : G ℚ Ω →* GL (Fin 2) (PadicAlgCl l), D.IsExt r W → Continuous W →
      (∀ g, (W g : Matrix (Fin 2) (Fin 2) (PadicAlgCl l)).det = ((D.η g : ℤˣ) : ℤ)) →
      Af.Level l (N * (discr K).natAbs) ![(e : ℤ), -(e : ℤ)] W ∧
      ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∀ s ∈ Ine (F := ℚ) A, (∀ ζ : Ω, ζ ^ N = 1 → s ζ = ζ) →
        (W s : Matrix (Fin 2) (Fin 2) (PadicAlgCl l)).charpoly =
          (Polynomial.X - Polynomial.C ((cycBar ℚ Ω l s ^ (e : ℤ) : (Qbar l)ˣ) : Qbar l)) *
            (Polynomial.X - Polynomial.C ((cycBar ℚ Ω l s ^ (-(e : ℤ)) : (Qbar l)ˣ) : Qbar l)) := by sorry
