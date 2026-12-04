-- Prove2me | Theorems.hex_c2.hex_43.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_word_smooth_0ca6bc967280
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_word_smooth_0ca6bc967280
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:13.144592+00:00
-- url     : https://prove2.me/theorems/c2433fac-ca01-5fc8-9436-b3d4e2c44ad6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand word smooth 0ca6bc967280: P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand word smooth 0ca6bc967280
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand word smooth 0ca6bc967280 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand word smooth 0ca6bc967280 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L40-L45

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_word_smooth_0ca6bc967280 (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π)
    (hb : ∀ i, b i ∈ HCSS.lieOf G) (p : List (Fin d)) {w : H} (hw : IsSmoothVec G π w) :
    IsSmoothVec G π (p.foldr (fun i w => dRep π (b i) w) w) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordExpand».«word_smooth» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_word_smooth_0ca6bc967280
