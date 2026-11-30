-- Prove2me | Theorems.hex_59.hex_48.Thm_GlobalTheory_pow_eq_of_associated_pow_irreducible
-- name    : GlobalTheory.pow_eq_of_associated_pow_irreducible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:17.313903+00:00
-- url     : https://prove2.me/theorems/5948a46a-b72e-5d39-96cb-0ad35ac4a077
-- title:
--   Global Theory: pow eq of associated pow irreducible
-- statement:
--   The Global Theory construction uses the pow eq of associated pow irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalHeightOneLocalization.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalHeightOneLocalization.lean#L6-L9

import Mathlib
import Definitions.hex_b4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalHeightOneLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.pow_eq_of_associated_pow_irreducible {W : Type} [CommRing W] [IsDomain W] {ϖ : W}
    (hϖ : Irreducible ϖ) {k n : ℕ} (h : Associated (ϖ ^ k) (ϖ ^ n)) : k = n := by sorry
