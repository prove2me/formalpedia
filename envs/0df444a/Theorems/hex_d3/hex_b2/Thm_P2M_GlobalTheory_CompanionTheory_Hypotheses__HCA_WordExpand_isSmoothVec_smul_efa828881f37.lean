-- Prove2me | Theorems.hex_d3.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_smul_efa828881f37
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_smul_efa828881f37
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:33.706374+00:00
-- url     : https://prove2.me/theorems/d3b20f8a-6ae7-5644-a0d3-5fd7e9f23089
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec smul efa828881f37: P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec smul efa828881f37
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec smul efa828881f37 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec smul efa828881f37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L21-L24

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_fa.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditive
import Definitions.hex_ce.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBound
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.WordExpand
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_smul_efa828881f37 (c : ℂ) {v : H} (hv : IsSmoothVec G π v) :
    IsSmoothVec G π (c • v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordExpand».«isSmoothVec_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_smul_efa828881f37
