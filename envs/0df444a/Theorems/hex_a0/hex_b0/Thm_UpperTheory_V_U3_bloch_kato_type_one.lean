-- Prove2me | Theorems.hex_a0.hex_b0.Thm_UpperTheory_V_U3_bloch_kato_type_one
-- name    : UpperTheory.V.U3.bloch_kato_type_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:09.424472+00:00
-- url     : https://prove2.me/theorems/a0b008fa-1048-5d7a-a05e-9143bc59679e
-- title:
--   U3: bloch kato type one
-- statement:
--   The U3 construction uses the bloch kato type one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/LiftingTheory.lean#L40-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/LiftingTheory.lean#L40-L84

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_96.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_TypeIIrrCyc
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_0c.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_LiftingTheory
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

theorem UpperTheory.V.U3.bloch_kato_type_one :
    CohInp → Af.AdVanishK → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ {r : G ℚ Ω →* GG 3 (PadicAlgCl l)} (h : D.IsPt U g₁ r), ∀ [IsCMField K] (ι : Qbar l ≃+* ℂ),
      TypeI D.η r → D.IsAutI ι r h.mult → Af.BlochKatoSelmerVanishes l (adRep r) := by sorry
