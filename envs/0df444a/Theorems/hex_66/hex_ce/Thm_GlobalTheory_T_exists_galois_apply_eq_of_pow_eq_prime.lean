-- Prove2me | Theorems.hex_66.hex_ce.Thm_GlobalTheory_T_exists_galois_apply_eq_of_pow_eq_prime
-- name    : GlobalTheory.T.exists_galois_apply_eq_of_pow_eq_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:42.79619+00:00
-- url     : https://prove2.me/theorems/66ce6a80-8609-5a00-b489-b85f27e87717
-- title:
--   T: exists galois apply eq of pow eq prime
-- statement:
--   The T construction uses the exists galois apply eq of pow eq prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTransitiveOnRootsOfPrimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTransitiveOnRootsOfPrimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bd.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTransitiveOnRootsOfPrime
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTransitiveOnRootsOfPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_galois_apply_eq_of_pow_eq_prime : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)), Prime π → ∀ (n : ℕ) (y z : Om l), y ^ n = ((π : ↥K.1) : Om l) → z ^ n = ((π : ↥K.1) : Om l) → 0 < n → ∃ g : ↥(GK K), (g : GQ l) y = z := by sorry
