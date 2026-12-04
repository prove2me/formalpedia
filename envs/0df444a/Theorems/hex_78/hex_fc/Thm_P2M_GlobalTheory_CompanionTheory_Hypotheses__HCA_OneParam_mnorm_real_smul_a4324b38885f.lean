-- Prove2me | Theorems.hex_78.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_mnorm_real_smul_a4324b38885f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_mnorm_real_smul_a4324b38885f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:04:13.937229+00:00
-- url     : https://prove2.me/theorems/78fca779-f726-549e-a401-1c768a1adb78
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA One Param mnorm real smul a4324b38885f: P2 M Global Theory Companion Theory Hypotheses  HCA One Param mnorm real smul a4324b38885f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA One Param mnorm real smul a4324b38885f construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA One Param mnorm real smul a4324b38885f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IterateRealSmul.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IterateRealSmul.lean#L19-L21

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeriesStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_67.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IterateRealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.OneParam
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_mnorm_real_smul_a4324b38885f (s : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : mnorm (s • X) = |s| * mnorm X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«OneParam».«mnorm_real_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_mnorm_real_smul_a4324b38885f
