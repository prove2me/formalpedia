-- Prove2me | Theorems.hex_9f.hex_03.Thm_GroundTheory_ProfCoh_QZ_mem_of_nsmul_eq_zero
-- name    : GroundTheory.ProfCoh.QZ.mem_of_nsmul_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:32.257943+00:00
-- url     : https://prove2.me/theorems/9f031de7-fd34-5646-a313-967bf50727ca
-- title:
--   QZ: mem of nsmul eq zero
-- statement:
--   The QZ construction uses the mem of nsmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L13-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L13-L74

import Mathlib
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
open GroundTheory.ProfCoh.QZ

theorem GroundTheory.ProfCoh.QZ.mem_of_nsmul_eq_zero (P : Set Nat.Primes) (H : AddSubgroup QZ)
    (hH : ∀ p ∈ P, ∀ x ∈ AddCommMonoid.primaryComponent QZ (p : ℕ), x ∈ H) :
    ∀ (n : ℕ), n ≠ 0 → (∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ P) →
      ∀ x : QZ, n • x = 0 → x ∈ H := by sorry
