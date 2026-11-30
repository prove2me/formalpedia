-- Prove2me | Theorems.hex_95.hex_20.Thm_PositivityTheory_RgJS_HomogeneousSumBound_summable_pi
-- name    : PositivityTheory.RgJS.HomogeneousSumBound.summable_pi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:08.039817+00:00
-- url     : https://prove2.me/theorems/9520fd35-9ba2-5931-b717-2754d4294453
-- title:
--   Homogeneous Sum Bound: summable pi
-- statement:
--   The Homogeneous Sum Bound construction uses the summable pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PolynomialGeometricSums/HomogeneousSumBound.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PolynomialGeometricSums/HomogeneousSumBound.lean#L73-L83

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

theorem PositivityTheory.RgJS.HomogeneousSumBound.summable_pi (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g) :
    ∀ k : ℕ, Summable fun l : Fin k → ℕ => ∏ j, g (l j)
  := by sorry
