-- Prove2me | Theorems.hex_ab.hex_84.Thm_PI_RootUnitModP_W_prime_eq_of_mem
-- name    : PI.RootUnitModP.W.prime_eq_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:32:17.407064+00:00
-- url     : https://prove2.me/theorems/ab843311-8dd1-5dda-b561-a7017a8e1d1a
-- title:
--   W: prime eq of mem
-- statement:
--   The W construction uses the prime eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootsOfUnityModPrime/RootUnitModPMain.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootsOfUnityModPrime/RootUnitModPMain.lean#L33-L45

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_8a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootsOfUnityModPrime_RootUnitModPMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.RootUnitModP PI.RootUnitModP.W
open NumberField IsDedekindDomain

theorem PI.RootUnitModP.W.prime_eq_of_mem {R : Type*} [CommRing R] (P : Ideal R) (hP : P ≠ ⊤) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpP : (p : R) ∈ P) (hqP : (q : R) ∈ P) : p = q := by sorry
