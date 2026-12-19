-- Prove2me | Theorems.hex_8b.hex_79.Thm_UpperTheory_GalS_NcW_char
-- name    : UpperTheory.GalS.NcW.char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:17:44.603491+00:00
-- url     : https://prove2.me/theorems/8b79bd57-6e19-50f7-a44f-44cfa0330a1b
-- title:
--   Nc W: char
-- statement:
--   The Nc W construction uses the char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/IsPotCrysAtOfMono0.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/IsPotCrysAtOfMono0.lean#L33-L39

import Definitions.hex_29.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_OpenUnr
import Definitions.hex_33.hex_67.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolCoeffZero
import Definitions.hex_cb.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_TemperedOfTrueCuspidal
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullDegreeLabelForcesTrivialWildInertiaStatement
import Definitions.hex_b3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHodgeOfCuspidalStatement
import Definitions.hex_cc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHodgeOfCuspidal
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepsOfCgTrue
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_IsPotCrysAtOfMono0
import Theorems.hex_27.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_IsCuspParam_unr
import Theorems.hex_a7.hex_e7.Thm_GlobalTheory_SerSys_LabParam_char
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_76.hex_a9.Thm_UpperTheory_GalN_RelA_char
import Theorems.hex_e0.hex_9c.Thm_UpperTheory_GalN_RelW_char
import Theorems.hex_3f.hex_94.Thm_UpperTheory_GalN_Spl_char
import Theorems.hex_b9.hex_6d.Thm_UpperTheory_GalS_RelW_char
import Theorems.hex_61.hex_ac.Thm_UpperTheory_Lit_Car_RelA_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {B : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver B w}

theorem UpperTheory.GalS.NcW.char {x c : WD h} (k : NcW x) (hc : c.lpDim = 1) (hu : c.unr) : NcW (x.lpChar c) := by sorry
