-- Prove2me | Theorems.hex_97.hex_18.Thm_GlobalTheory_LocDivEtale_exists_dvd_mul_pow
-- name    : GlobalTheory.LocDivEtale.exists_dvd_mul_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:29.694408+00:00
-- url     : https://prove2.me/theorems/971803c6-2921-40df-85a3-6064f58082f7
-- title:
--   Loc Div Etale: exists dvd mul pow
-- statement:
--   The Loc Div Etale construction uses the exists dvd mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdMulPowEtaleNbhdZeroLocus.lean#L74-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdMulPowEtaleNbhdZeroLocus.lean#L74-L130

import Mathlib
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_09.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdMulPowEtaleNbhdZeroLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AffineCurveNbhd
noncomputable section
open GlobalTheory GlobalTheory.LocDivEtale
open IsLocalRing

theorem GlobalTheory.LocDivEtale.exists_dvd_mul_pow : ∀ (B A' : Type) [CommRing B] [IsDedekindDomain B] [CommRing A'] [Algebra B A']
    [Algebra.Etale B A'] (f : B), f ≠ 0 → IsNbhd B A' f → ∀ a ∈ nonZeroDivisors A', ∀ M : Ideal A', M.IsMaximal →
    algebraMap B A' f ∈ M → ∃ s ∉ M, ∃ N : ℕ, a ∣ s * algebraMap B A' f ^ N := by sorry
