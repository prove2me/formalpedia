-- Prove2me | Theorems.hex_8e.hex_e5.Thm_GlobalTheory_CompanionTheory_SemistableLocal_isDomain_quotient_prod_X_sub_C
-- name    : GlobalTheory.CompanionTheory.SemistableLocal.isDomain_quotient_prod_X_sub_C
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:17.17138+00:00
-- url     : https://prove2.me/theorems/8ee52551-e2b5-4be0-a724-267a9926901a
-- title:
--   Semistable Local: is Domain quotient prod X sub C
-- statement:
--   The Semistable Local construction uses the is Domain quotient prod X sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableModelRingIsDomain.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableModelRingIsDomain.lean#L82-L95

import Mathlib
import Definitions.hex_d4.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableModelRingIsDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SemistableLocal

theorem GlobalTheory.CompanionTheory.SemistableLocal.isDomain_quotient_prod_X_sub_C :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
      ∀ (m r : ℕ), 1 ≤ r → r ≤ m →
        IsDomain (MvPolynomial (Fin m) O ⧸ Ideal.span
          {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) -
            MvPolynomial.C ϖ}) := by sorry
