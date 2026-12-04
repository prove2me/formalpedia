-- Prove2me | Theorems.hex_a5.hex_6c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_orthogonal_kstable_8a426276d333
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_orthogonal_kstable_8a426276d333
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:05:05.21065+00:00
-- url     : https://prove2.me/theorems/a56cf7a9-c9b5-50a1-891c-f76898cbe4dd
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic orthogonal kstable 8a426276d333: P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic orthogonal kstable 8a426276d333
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic orthogonal kstable 8a426276d333 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic orthogonal kstable 8a426276d333 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsIsotypicSum.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsIsotypicSum.lean#L23-L36

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_56.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsIsotypicSum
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Isotypic
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_orthogonal_kstable_8a426276d333 (hG : IsLinRed G) (hA : IsAdmOn G π) {S : Submodule ℂ H}
    (hS : IsKStable G π S) : IsKStable G π Sᗮ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Isotypic».«orthogonal_kstable» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_orthogonal_kstable_8a426276d333
