-- Prove2me | Theorems.hex_b1.hex_8f.Thm_LateralTheory_E_PrimitiveRootLocalization_comap_surj
-- name    : LateralTheory.E.PrimitiveRootLocalization.comap_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:32.660325+00:00
-- url     : https://prove2.me/theorems/b18fd9c8-db10-5578-958e-ac4a13657bca
-- title:
--   Primitive Root Localization: comap surj
-- statement:
--   The Primitive Root Localization construction uses the comap surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimitiveRootLocalization.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimitiveRootLocalization.lean#L44-L59

import Definitions.hex_8e.hex_89.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneLocPf
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_1b.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_PrimitiveRootLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PrimitiveRootLocalization
variable {A : Type} [CommRing A] (q : ℕ) [NeZero q] (hq : IsUnit (q : A))

theorem LateralTheory.E.PrimitiveRootLocalization.comap_surj : Function.Surjective (PrimeSpectrum.comap (algebraMap A (cycPair q hq).Ring)) := by sorry
