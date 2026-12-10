-- Prove2me | Theorems.hex_c1.hex_ad.Thm_Formalism_MainNotions_Proposition5Numerics_slice_sum
-- name    : Formalism.MainNotions.Proposition5Numerics.slice_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T01:04:14.947011+00:00
-- url     : https://prove2.me/theorems/c1ad061e-ee67-55c4-94c6-2dfcc788ff1a
-- title:
--   Proposition5 Numerics: slice sum
-- statement:
--   The Proposition5 Numerics construction uses the slice sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L67-L76

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)

theorem Formalism.MainNotions.Proposition5Numerics.slice_sum : F = ∑ M ∈ F.support.image (offT T), sliceT T F M * monomial M 1 := by sorry
