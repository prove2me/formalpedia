-- Prove2me | Theorems.hex_99.hex_77.Thm_Formalism_MainNotions_LeviCoordinates_rrk_amgm
-- name    : Formalism.MainNotions.LeviCoordinates.rrk_amgm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:22:52.743976+00:00
-- url     : https://prove2.me/theorems/9977a19b-ed12-500e-96ce-30e1f2c966ba
-- title:
--   Levi Coordinates: rrk amgm
-- statement:
--   The Levi Coordinates construction uses the rrk amgm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfTriangleInequality.lean#L53-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfTriangleInequality.lean#L53-L69

import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Definitions.hex_56.hex_b4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfTriangleInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (decExp)

theorem Formalism.MainNotions.LeviCoordinates.rrk_amgm {a b k P Q W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hW : 0 ≤ W) (hP : 0 ≤ P) (haP : a ≤ k * P)
    (hbQ : b ≤ k * Q) (hPQ : P * Q ≤ W ^ 2) : a * b ≤ k * W * ((a + b) / 2) := by sorry
