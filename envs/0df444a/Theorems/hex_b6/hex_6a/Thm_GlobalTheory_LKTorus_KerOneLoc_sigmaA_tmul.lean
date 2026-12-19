-- Prove2me | Theorems.hex_b6.hex_6a.Thm_GlobalTheory_LKTorus_KerOneLoc_sigmaA_tmul
-- name    : GlobalTheory.LKTorus.KerOneLoc.sigmaA_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:53:57.627691+00:00
-- url     : https://prove2.me/theorems/b66a48bd-c431-58db-af40-fc8327391358
-- title:
--   Ker One Loc: sigma A tmul
-- statement:
--   The Ker One Loc construction uses the sigma A tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalH1TrivialIffRationalNorm.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalH1TrivialIffRationalNorm.lean#L64-L66

import Mathlib
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromKSurjective
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraMapMemMaximalRealSubfieldIff
import Definitions.hex_74.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSqrtTotallyNegative
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSquareOneAddFourMul
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
import Definitions.hex_20.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnramifiedAtOfIsSplitAt
import Definitions.hex_28.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedAdjoinSqrtOfNotMem
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_85.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalH1TrivialIffRationalNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.KerOneLoc
open GlobalTheory.LKTorus.KerOne
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]

theorem GlobalTheory.LKTorus.KerOneLoc.sigmaA_tmul (A : Type) [CommRing A] [Algebra K A] (c : L →ₐ[ℚ] L)
    (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) (s : A) (y : L) :
    sigmaA A c hcK (s ⊗ₜ y) = s ⊗ₜ c y := by sorry

attribute [defeq] GlobalTheory.LKTorus.KerOneLoc.sigmaA_tmul
