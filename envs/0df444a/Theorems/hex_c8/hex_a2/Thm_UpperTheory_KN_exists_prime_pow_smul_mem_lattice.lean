-- Prove2me | Theorems.hex_c8.hex_a2.Thm_UpperTheory_KN_exists_prime_pow_smul_mem_lattice
-- name    : UpperTheory.KN.exists_prime_pow_smul_mem_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:16.210479+00:00
-- url     : https://prove2.me/theorems/c8a28b86-fb0d-5244-b7d8-9c27b5242ca0
-- title:
--   KN: exists prime pow smul mem lattice
-- statement:
--   The KN construction uses the exists prime pow smul mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsPrimePowSmulMemLattice.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsPrimePowSmulMemLattice.lean#L26-L31

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_2a.hex_f7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticePowerSmul
import Definitions.hex_65.hex_a8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsPrimePowSmulMemLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem UpperTheory.KN.exists_prime_pow_smul_mem_lattice :
    ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l) (T : QLat LL) (v : T.V), ∃ (n : ℕ) (x : ↥T.L.T), (x : T.V) = ((l : ℚ_[l]) ^ n) • v := by sorry
