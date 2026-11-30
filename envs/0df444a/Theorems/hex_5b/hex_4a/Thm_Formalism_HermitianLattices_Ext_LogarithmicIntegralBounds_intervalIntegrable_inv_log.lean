-- Prove2me | Theorems.hex_5b.hex_4a.Thm_Formalism_HermitianLattices_Ext_LogarithmicIntegralBounds_intervalIntegrable_inv_log
-- name    : Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds.intervalIntegrable_inv_log
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:19:01.151921+00:00
-- url     : https://prove2.me/theorems/5b4a3cbb-db06-48a2-84c5-f0c57cec97b1
-- title:
--   Logarithmic Integral Bounds: interval Integrable inv log
-- statement:
--   The Logarithmic Integral Bounds construction uses the interval Integrable inv log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/MSqCount.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/MSqCount.lean#L32-L46

import Mathlib
import Definitions.hex_20.hex_bd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MeanSquareHypWIff
import Definitions.hex_b0.hex_62.Def_Formalism_LandauZeroFreeBounds_LogDerivRegionChiOf
import Definitions.hex_86.hex_b4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2

theorem Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds.intervalIntegrable_inv_log {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume a b := by sorry
