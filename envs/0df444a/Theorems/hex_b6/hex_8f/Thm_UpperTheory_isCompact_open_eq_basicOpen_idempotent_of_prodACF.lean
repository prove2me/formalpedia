-- Prove2me | Theorems.hex_b6.hex_8f.Thm_UpperTheory_isCompact_open_eq_basicOpen_idempotent_of_prodACF
-- name    : UpperTheory.isCompact_open_eq_basicOpen_idempotent_of_prodACF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:33.401054+00:00
-- url     : https://prove2.me/theorems/b68f7de9-dc2d-5206-80f5-656e0e0bd6d8
-- title:
--   Upper Theory: is Compact open eq basic Open idempotent of prod ACF
-- statement:
--   The Upper Theory construction uses the is Compact open eq basic Open idempotent of prod ACF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsCompactOpenEqBasicOpenIdempotentOfProdACF.lean#L6-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsCompactOpenEqBasicOpenIdempotentOfProdACF.lean#L6-L38

import Mathlib
import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_2a.hex_3e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsCompactOpenEqBasicOpenIdempotentOfProdACF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace LateralTheory.E.BuildCut

theorem UpperTheory.isCompact_open_eq_basicOpen_idempotent_of_prodACF :
    ∀ {W : Type} [CommRing W], ProdACF W → ∀ (V : Opens (PrimeSpectrum W)), IsCompact (V : Set (PrimeSpectrum W)) →
        ∃ e : W, IsIdempotentElem e ∧ (V : Set (PrimeSpectrum W)) = (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum W)) := by sorry
