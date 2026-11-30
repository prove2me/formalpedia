-- Prove2me | Theorems.hex_74.hex_f8.Thm_PositivityTheory_RgJS_HomogeneousSumBound_pow_le
-- name    : PositivityTheory.RgJS.HomogeneousSumBound.pow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:05.200526+00:00
-- url     : https://prove2.me/theorems/74f8bcba-9d7c-5dda-be44-a01406f24870
-- title:
--   Homogeneous Sum Bound: pow le
-- statement:
--   The Homogeneous Sum Bound construction uses the pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PolynomialGeometricSums/HomogeneousSumBound.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PolynomialGeometricSums/HomogeneousSumBound.lean#L11-L33

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d2.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PolynomialGeometricSums_HomogeneousSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.HomogeneousSumBound

theorem PositivityTheory.RgJS.HomogeneousSumBound.pow_le (A : ℝ) (hA : 0 < A) (p l k : ℕ) (h1 : p ≤ l + k) (h2 : l ≤ p + k) :
    A ^ p ≤ A ^ l * max A A⁻¹ ^ k := by sorry
