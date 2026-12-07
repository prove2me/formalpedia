-- Prove2me | Theorems.hex_b4.hex_13.Thm_UpperTheory_GalS_NcW_of_unr
-- name    : UpperTheory.GalS.NcW.of_unr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:55:53.545897+00:00
-- url     : https://prove2.me/theorems/b413230d-2cd7-544b-a08b-aa922c7633e4
-- title:
--   Nc W: of unr
-- statement:
--   The Nc W construction uses the of unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/InePolOfUnr.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/InePolOfUnr.lean#L22-L29

import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConj
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspAOfAb
import Definitions.hex_53.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobal
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Theorems.hex_88.hex_15.Thm_UpperTheory_GalS_Nc_of_unr
import Theorems.hex_dc.hex_dd.Thm_UpperTheory_GalS_Sqf_of_unr
import Theorems.hex_28.hex_e7.Thm_UpperTheory_GalS_Tm_of_unr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.GalS
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {B : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver B w}

theorem UpperTheory.GalS.NcW.of_unr {y : WD h} (u : y.unr) : NcW y := by sorry
