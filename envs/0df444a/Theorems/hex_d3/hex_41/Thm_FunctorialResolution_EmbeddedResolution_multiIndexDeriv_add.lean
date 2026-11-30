-- Prove2me | Theorems.hex_d3.hex_41.Thm_FunctorialResolution_EmbeddedResolution_multiIndexDeriv_add
-- name    : FunctorialResolution.EmbeddedResolution.multiIndexDeriv_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T10:48:17.519084+00:00
-- url     : https://prove2.me/theorems/d341a21e-10dc-44ab-9015-f39a3fcc9118
-- title:
--   Embedded Resolution: multi Index Deriv add
-- statement:
--   The Embedded Resolution construction uses the multi Index Deriv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/MultiIndexDerivation.lean#L413-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/MultiIndexDerivation.lean#L413-L416

import Mathlib
import Definitions.hex_e4.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_MultiIndexDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

theorem FunctorialResolution.EmbeddedResolution.multiIndexDeriv_add {h : ℕ} (D : Fin h → Derivation k R R)
    (hD : ∀ i j : Fin h, ∀ x : R, D i (D j x) = D j (D i x)) (α β : Fin h → ℕ) (x : R) :
    multiIndexDeriv D (α + β) x = multiIndexDeriv D α (multiIndexDeriv D β x) := by sorry
