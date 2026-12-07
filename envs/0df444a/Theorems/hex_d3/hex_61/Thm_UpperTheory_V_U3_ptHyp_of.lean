-- Prove2me | Theorems.hex_d3.hex_61.Thm_UpperTheory_V_U3_ptHyp_of
-- name    : UpperTheory.V.U3.ptHyp_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:43:23.736879+00:00
-- url     : https://prove2.me/theorems/d361ee27-c610-599e-a7a8-6387eae29589
-- title:
--   U3: pt Hyp of
-- statement:
--   The U3 construction uses the pt Hyp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/PtHypOf.lean#L64-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/PtHypOf.lean#L64-L89

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_13.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsPtOf
import Definitions.hex_8b.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_RootOfCharpoly
import Definitions.hex_3f.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_TanCocIsBK
import Definitions.hex_23.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BlochKatoNonpositiveWeight
import Definitions.hex_0c.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_LiftingTheory
import Definitions.hex_bd.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ReducibleThreeDim
import Definitions.hex_04.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CoboundaryLemmaNoColumn
import Definitions.hex_09.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtShape
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_c2.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtHypOf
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

theorem UpperTheory.V.U3.ptHyp_of :
    Inp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ (S : D.Ring U g₁), ∀ [IsCMField K] (ι : Qbar l ≃+* ℂ), Aut.AutB D ι g₁ → Aut.LemW D ι g₁ →
      ∀ x₀ : S.R →ₐ[c.O] c.O, IsBase D.η D.Ψ S.r.hom x₀ → PtHyp D.η S.r.hom x₀ := by sorry
