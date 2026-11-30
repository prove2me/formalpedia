-- Prove2me | Theorems.hex_73.hex_b0.Thm_ReciprocityTheory_CA_IsCMMod_associatedPrimes_eq_minimalPrimes
-- name    : ReciprocityTheory.CA.IsCMMod.associatedPrimes_eq_minimalPrimes
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:07:12.653799+00:00
-- url     : https://prove2.me/theorems/73b0c6d8-f864-4001-bd75-6f1c1a27b848
-- title:
--   Is CMMod: associated Primes eq minimal Primes
-- statement:
--   The Is CMMod construction uses the associated Primes eq minimal Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/CommutativeAlgebra/CohenMacaulay/Unmixed.lean#L110-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/CommutativeAlgebra/CohenMacaulay/Unmixed.lean#L110-L150

import Definitions.hex_a0.hex_46.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ExistsIsRegularAppendOfModDepthGE
import Definitions.hex_97.hex_e3.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_AssDim
import Definitions.hex_82.hex_fc.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_Unmixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.CA
open IsLocalRing RingTheory.Sequence
variable {R : Type*} [CommRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem ReciprocityTheory.CA.IsCMMod.associatedPrimes_eq_minimalPrimes (h : IsCMMod R M) :
    associatedPrimes R M = (Module.annihilator R M).minimalPrimes := by sorry
