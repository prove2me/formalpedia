-- Prove2me | Theorems.hex_82.hex_7c.Thm_GlobalTheory_LogDR_round_coeff_mem
-- name    : GlobalTheory.LogDR.round_coeff_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:44:53.679489+00:00
-- url     : https://prove2.me/theorems/827c9286-27f6-57ce-9f6e-9be20c0bdf24
-- title:
--   Log DR: round coeff mem
-- statement:
--   The Log DR construction uses the round coeff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubringOfPthPowerTwistedMonomialMem.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubringOfPthPowerTwistedMonomialMem.lean#L6-L36

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubringOfPthPowerTwistedMonomialMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory

theorem GlobalTheory.LogDR.round_coeff_mem : ∀ (K : Type) [Field K] (p : ℕ) (A : Subring K) (n : ℕ) (x : Fin n → Kˣ) (I J : Finset (Fin n)) (t : Kˣ) (r : Fin n → ℕ) (g : K), 0 < p → AlgChart A x → (∀ j, r j < p) → g ^ p * ((t ^ p * ∏ j ∈ J, x j ^ r j : Kˣ) : K) / ∏ j ∈ I \ J, (x j : K) ∈ A → g * t / ∏ j ∈ I \ J, (x j : K) ∈ A := by sorry
