-- Prove2me | Theorems.hex_be.hex_5f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_deriv_nonneg_of_nonneg_right_c99a39566e56
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_deriv_nonneg_of_nonneg_right_c99a39566e56
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:50.877806+00:00
-- url     : https://prove2.me/theorems/be5f5331-e770-5854-86a6-5f101e1c64bf
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA deriv nonneg of nonneg right c99a39566e56: P2 M Global Theory Companion Theory Hypotheses  HCA deriv nonneg of nonneg right c99a39566e56
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA deriv nonneg of nonneg right c99a39566e56 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA deriv nonneg of nonneg right c99a39566e56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorHermitianFormGrowth.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorHermitianFormGrowth.lean#L9-L14

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_ae.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorHermitianFormGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_deriv_nonneg_of_nonneg_right_c99a39566e56 {e : ℝ → ℝ} {e' : ℝ} (h : HasDerivAt e e' 0) (h0 : e 0 = 0)
    (hpos : ∀ t, 0 < t → 0 ≤ e t) : 0 ≤ e' := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«deriv_nonneg_of_nonneg_right» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_deriv_nonneg_of_nonneg_right_c99a39566e56
