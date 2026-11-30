-- Prove2me | Theorems.hex_65.hex_51.Thm_P2M_GlobalTheory_Glob_ThetaParity_jacobiTheta__shift_eq_zero_iff_78f5da6c2bd6
-- name    : P2M_GlobalTheory_Glob_ThetaParity_jacobiTheta__shift_eq_zero_iff_78f5da6c2bd6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:11:17.241067+00:00
-- url     : https://prove2.me/theorems/65512756-c766-520b-ae1d-feb590cb7b11
-- title:
--   P2 M Global Theory Glob Theta Parity jacobi Theta  shift eq zero iff 78f5da6c2bd6: P2 M Global Theory Glob Theta Parity jacobi Theta  shift eq zero iff 78f5da6c2bd6
-- statement:
--   The P2 M Global Theory Glob Theta Parity jacobi Theta  shift eq zero iff 78f5da6c2bd6 construction uses the P2 M Global Theory Glob Theta Parity jacobi Theta  shift eq zero iff 78f5da6c2bd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ThetaCharHalfPeriodEqZeroIff.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ThetaCharHalfPeriodEqZeroIff.lean#L48-L50

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_e3.hex_fb.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FourFoldOrthogonalSum
import Definitions.hex_55.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaCharHalfPeriodEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.ThetaParity
open Complex

theorem P2M_GlobalTheory_Glob_ThetaParity_jacobiTheta__shift_eq_zero_iff_78f5da6c2bd6 (z τ : ℂ) (k l : ℤ) :
    jacobiTheta₂ (z + (k : ℂ) + (l : ℂ) * τ) τ = 0 ↔ jacobiTheta₂ z τ = 0 := by sorry

alias «GlobalTheory».«Glob».«ThetaParity».«jacobiTheta₂_shift_eq_zero_iff» := P2M_GlobalTheory_Glob_ThetaParity_jacobiTheta__shift_eq_zero_iff_78f5da6c2bd6
