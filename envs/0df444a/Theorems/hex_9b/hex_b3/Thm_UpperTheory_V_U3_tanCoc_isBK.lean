-- Prove2me | Theorems.hex_9b.hex_b3.Thm_UpperTheory_V_U3_tanCoc_isBK
-- name    : UpperTheory.V.U3.tanCoc_isBK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:44:54.151519+00:00
-- url     : https://prove2.me/theorems/9bb3d5e4-e63d-5d09-ade3-e00b453598b2
-- title:
--   U3: tan Coc is BK
-- statement:
--   The U3 construction uses the tan Coc is BK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/TanCocIsBK.lean#L162-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/TanCocIsBK.lean#L162-L222

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_aa.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtDual
import Definitions.hex_29.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_BkAbove
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_96.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtFinFinite
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_3f.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_TanCocIsBK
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

theorem UpperTheory.V.U3.tanCoc_isBK :
    CohInp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ (S : D.Ring U g₁),
      ∀ F : S.R →ₐ[c.O] DualNumber (PadicAlgCl l), IsLocPt (dualFst F) →
        tanCoc F S.r.hom ∈ Z1 (adRep (push (dualFst F) S.r.hom)) ∧ Af.IsBK l (adRep (push (dualFst F) S.r.hom)) (tanCoc F S.r.hom) := by sorry
