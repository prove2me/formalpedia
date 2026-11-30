-- Prove2me | Theorems.hex_71.hex_1a.Thm_GlobalTheory_AbsIntClosedLocal_henselian_isAlgClosed_pow_surj
-- name    : GlobalTheory.AbsIntClosedLocal.henselian_isAlgClosed_pow_surj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:37:23.887581+00:00
-- url     : https://prove2.me/theorems/711a36b3-76b0-4e0b-86de-2beee715c1ed
-- title:
--   Abs Int Closed Local: henselian is Alg Closed pow surj
-- statement:
--   The Abs Int Closed Local construction uses the henselian is Alg Closed pow surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootSubMemOfEvalMem.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootSubMemOfEvalMem.lean#L45-L66

import Mathlib
import Definitions.hex_73.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootSubMemOfEvalMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.AbsIntClosedLocal

theorem GlobalTheory.AbsIntClosedLocal.henselian_isAlgClosed_pow_surj :
    ∀ (T : Type) [CommRing T] [IsLocalRing T], (IsDomain T ∧ ∀ f : Polynomial T, f.Monic →
      0 < f.natDegree → ∃ x : T, f.eval x = 0) →
      HenselianLocalRing T ∧ IsAlgClosed (ResidueField T) ∧
        ∀ (n : ℕ) (u : Tˣ), 0 < n → ∃ v : Tˣ, v ^ n = u := by sorry
