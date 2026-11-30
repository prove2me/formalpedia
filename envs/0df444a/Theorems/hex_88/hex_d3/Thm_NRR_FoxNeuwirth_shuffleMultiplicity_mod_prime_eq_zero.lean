-- Prove2me | Theorems.hex_88.hex_d3.Thm_NRR_FoxNeuwirth_shuffleMultiplicity_mod_prime_eq_zero
-- name    : NRR.FoxNeuwirth.shuffleMultiplicity_mod_prime_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:51.201191+00:00
-- url     : https://prove2.me/theorems/88d3e61a-3203-5ea4-b92d-f3e408bb0dcb
-- title:
--   Fox Neuwirth: shuffle Multiplicity mod prime eq zero
-- statement:
--   The Fox Neuwirth construction uses the shuffle Multiplicity mod prime eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L65-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L65-L68

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
variable {p k : ℕ}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.shuffleMultiplicity_mod_prime_eq_zero
    (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) :
    shuffleMultiplicity p k % p = 0 := by sorry
