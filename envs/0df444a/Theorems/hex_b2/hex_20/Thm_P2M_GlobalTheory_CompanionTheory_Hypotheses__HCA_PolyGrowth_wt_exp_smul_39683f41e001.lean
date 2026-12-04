-- Prove2me | Theorems.hex_b2.hex_20.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_exp_smul_39683f41e001
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_exp_smul_39683f41e001
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:03:38.519853+00:00
-- url     : https://prove2.me/theorems/b220b818-5b8e-5be4-86d6-c73b3f3c8b54
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt exp smul 39683f41e001: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt exp smul 39683f41e001
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt exp smul 39683f41e001 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt exp smul 39683f41e001 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L144-L147

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_exp_smul_39683f41e001 {L : Matrix (Fin n) (Fin n) ℂ} (hL : L.IsHermitian) (s : ℝ) :
    wt (NormedSpace.exp (s • L)) = ∑ i, Real.exp (2 * s * hL.eigenvalues i) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«wt_exp_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_exp_smul_39683f41e001
