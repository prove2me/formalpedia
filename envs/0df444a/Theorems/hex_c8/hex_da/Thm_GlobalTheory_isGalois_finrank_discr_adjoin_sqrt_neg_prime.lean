-- Prove2me | Theorems.hex_c8.hex_da.Thm_GlobalTheory_isGalois_finrank_discr_adjoin_sqrt_neg_prime
-- name    : GlobalTheory.isGalois_finrank_discr_adjoin_sqrt_neg_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:56.55061+00:00
-- url     : https://prove2.me/theorems/c8da24cb-4a6c-43e6-99e2-38f84977a46d
-- title:
--   Global Theory: is Galois finrank discr adjoin sqrt neg prime
-- statement:
--   The Global Theory construction uses the is Galois finrank discr adjoin sqrt neg prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuadraticFieldDiscPrimeThreeModFour.lean#L106-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuadraticFieldDiscPrimeThreeModFour.lean#L106-L123

import Mathlib
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_7a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuadraticFieldDiscPrimeThreeModFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Polynomial
open GlobalTheory

theorem GlobalTheory.isGalois_finrank_discr_adjoin_sqrt_neg_prime :
    ∀ (q : ℕ) (x : ℂ), q.Prime → q % 4 = 3 → x ^ 2 = -(q : ℂ) → ∀ [NumberField ℚ⟮x⟯],
      IsGalois ℚ ℚ⟮x⟯ ∧ Module.finrank ℚ ℚ⟮x⟯ = 2 ∧ (NumberField.discr ℚ⟮x⟯).natAbs = q := by sorry
