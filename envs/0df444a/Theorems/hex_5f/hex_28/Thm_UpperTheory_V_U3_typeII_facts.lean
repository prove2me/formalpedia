-- Prove2me | Theorems.hex_5f.hex_28.Thm_UpperTheory_V_U3_typeII_facts
-- name    : UpperTheory.V.U3.typeII_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:03.709476+00:00
-- url     : https://prove2.me/theorems/5f28262d-0e11-5b94-9d4d-b351517f3ef3
-- title:
--   U3: type II facts
-- statement:
--   The U3 construction uses the type II facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/CoboundaryLemmaNoColumn.lean#L135-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/CoboundaryLemmaNoColumn.lean#L135-L215

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_f2.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PowEqOneOfUnr
import Definitions.hex_8e.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtInertiaAway
import Definitions.hex_18.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtIneL
import Definitions.hex_9c.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsLieElementMiddleBlockPart
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_eb.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfIsIntegral
import Definitions.hex_04.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CoboundaryLemmaNoColumn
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

theorem UpperTheory.V.U3.typeII_facts :
    CohInp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ {r : G ℚ Ω →* GG 3 (PadicAlgCl l)} (h : D.IsPt U g₁ r),
      TypeII D.η r → (∀ g ∈ D.η.ker, (r g).mat 1 1 = 1) ∧ (∀ g ∈ D.η.ker, (corner (r g).mat).det = 1) ∧
        ∃ W : G ℚ Ω →* GL (Fin 2) (PadicAlgCl l), D.IsExt r W ∧ Continuous W ∧ Af.IsIrr W ∧
          (∀ g, (W g : Matrix (Fin 2) (Fin 2) (PadicAlgCl l)) = Wfun r g) ∧
          ∀ g, (W g : Matrix (Fin 2) (Fin 2) (PadicAlgCl l)).det = ((D.η g : ℤˣ) : ℤ) := by sorry
