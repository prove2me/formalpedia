-- Prove2me | Theorems.hex_5f.hex_23.Thm_UpperTheory_GalN_RelW_of_eq
-- name    : UpperTheory.GalN.RelW.of_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:32.784568+00:00
-- url     : https://prove2.me/theorems/5f23add9-a03f-582a-aa32-376e06d32b7a
-- title:
--   Rel W: of eq
-- statement:
--   The Rel W construction uses the of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AdmissibleTemperedUnramified.lean#L114-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AdmissibleTemperedUnramified.lean#L114-L114

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Theorems.hex_a4.hex_42.Thm_UpperTheory_Lit_Car_Cusp_of_eq
import Theorems.hex_d9.hex_95.Thm_UpperTheory_Lit_Car_RelA_of_eq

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

theorem UpperTheory.GalN.RelW.of_eq {w : PlE H} {x y : A.LP w} (e : x = y) : RelW N A x y := by sorry
