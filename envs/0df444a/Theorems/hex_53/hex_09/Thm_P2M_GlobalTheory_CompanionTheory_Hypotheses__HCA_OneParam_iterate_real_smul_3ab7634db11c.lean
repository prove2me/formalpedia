-- Prove2me | Theorems.hex_53.hex_09.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_iterate_real_smul_3ab7634db11c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_iterate_real_smul_3ab7634db11c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:04:28.321586+00:00
-- url     : https://prove2.me/theorems/53092324-b34d-555b-a0c6-27819652a2af
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA One Param iterate real smul 3ab7634db11c: P2 M Global Theory Companion Theory Hypotheses  HCA One Param iterate real smul 3ab7634db11c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA One Param iterate real smul 3ab7634db11c construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA One Param iterate real smul 3ab7634db11c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IterateRealSmul.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IterateRealSmul.lean#L35-L43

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_iterate_real_smul_3ab7634db11c (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {v : H} (hs : IsSmoothVec G π v)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) (s : ℝ) (m : ℕ) :
    (dRep π (s • X))^[m] v = ((s : ℂ) ^ m) • (dRep π X)^[m] v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«OneParam».«iterate_real_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_iterate_real_smul_3ab7634db11c
