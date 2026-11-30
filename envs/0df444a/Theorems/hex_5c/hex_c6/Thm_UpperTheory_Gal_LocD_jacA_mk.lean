-- Prove2me | Theorems.hex_5c.hex_c6.Thm_UpperTheory_Gal_LocD_jacA_mk
-- name    : UpperTheory.Gal.LocD.jacA_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:23:23.790322+00:00
-- url     : https://prove2.me/theorems/5cc6ef75-042e-560d-9cf8-dc43a7da8df3
-- title:
--   Loc D: jac A mk
-- statement:
--   The Loc D construction uses the jac A mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/SgMemUnipB.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/SgMemUnipB.lean#L68-L69

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_93.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_SgMemUnipB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix MeasureTheory UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.Gal UpperTheory.Gal.LocD
variable {E : Type} [Field E] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem UpperTheory.Gal.LocD.jacA_mk {σ : E ≃+* E} {π : Representation ℂ (GL (Fin n) E) V} {A : V →ₗ[ℂ] V} (hA : Semi σ π A) (v : V) :
    jacA hA (Submodule.Quotient.mk v) = Submodule.Quotient.mk (A v) := by sorry
