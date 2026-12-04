-- Prove2me | Theorems.hex_bf.hex_8b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_add_f7b367c52e41
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_add_f7b367c52e41
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:55.865284+00:00
-- url     : https://prove2.me/theorems/bf8bf401-c4b1-5094-b9f2-b8d410171fd7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec add f7b367c52e41: P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec add f7b367c52e41
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec add f7b367c52e41 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec add f7b367c52e41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L15-L19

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_add_f7b367c52e41 {u v : H} (hu : IsSmoothVec G π u) (hv : IsSmoothVec G π v) :
    IsSmoothVec G π (u + v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordExpand».«isSmoothVec_add» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_add_f7b367c52e41
