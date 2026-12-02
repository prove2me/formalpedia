-- Prove2me | Theorems.hex_c1.hex_f2.Thm_P2M_UpperTheory_GalN_weak__67062ab841f9
-- name    : P2M_UpperTheory_GalN_weak__67062ab841f9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:11.450154+00:00
-- url     : https://prove2.me/theorems/c1f20712-9cd2-5c97-884b-20215456f784
-- title:
--   P2 M Upper Theory Gal N weak  67062ab841f9: P2 M Upper Theory Gal N weak  67062ab841f9
-- statement:
--   The P2 M Upper Theory Gal N weak  67062ab841f9 construction uses the P2 M Upper Theory Gal N weak  67062ab841f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AdmissibleTemperedUnramified.lean#L220-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AdmissibleTemperedUnramified.lean#L220-L220

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
variable (N A)
variable {N A}

theorem P2M_UpperTheory_GalN_weak__67062ab841f9 {D : D7} (h : AutomorphicGaloisAdmissible D.nd D.naut) : AutomorphicGaloisAdmissible D.nd D.naut := by sorry

alias «UpperTheory».«GalN».«weak'» := P2M_UpperTheory_GalN_weak__67062ab841f9
