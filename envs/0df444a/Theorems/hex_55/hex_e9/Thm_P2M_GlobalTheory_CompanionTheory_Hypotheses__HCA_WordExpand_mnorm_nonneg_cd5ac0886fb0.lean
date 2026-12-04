-- Prove2me | Theorems.hex_55.hex_e9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_mnorm_nonneg_cd5ac0886fb0
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_mnorm_nonneg_cd5ac0886fb0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:06:02.414242+00:00
-- url     : https://prove2.me/theorems/55e90cfc-1e6d-52dd-ba10-c55148be71e2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand mnorm nonneg cd5ac0886fb0: P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand mnorm nonneg cd5ac0886fb0
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand mnorm nonneg cd5ac0886fb0 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand mnorm nonneg cd5ac0886fb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L97-L98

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
variable {d : ℕ} {b : Fin d → Matrix (Fin n) (Fin n) ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_mnorm_nonneg_cd5ac0886fb0 (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ mnorm X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordExpand».«mnorm_nonneg» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_mnorm_nonneg_cd5ac0886fb0
