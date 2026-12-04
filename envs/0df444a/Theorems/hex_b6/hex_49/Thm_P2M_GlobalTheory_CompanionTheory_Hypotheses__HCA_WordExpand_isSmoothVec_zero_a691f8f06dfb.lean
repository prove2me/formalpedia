-- Prove2me | Theorems.hex_b6.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_zero_a691f8f06dfb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_zero_a691f8f06dfb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:02:57.548342+00:00
-- url     : https://prove2.me/theorems/b649ed36-f8b7-5c79-8c54-918f04c82204
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec zero a691f8f06dfb: P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec zero a691f8f06dfb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec zero a691f8f06dfb construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec zero a691f8f06dfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L26-L27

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_zero_a691f8f06dfb : IsSmoothVec G π (0 : H) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordExpand».«isSmoothVec_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_zero_a691f8f06dfb
