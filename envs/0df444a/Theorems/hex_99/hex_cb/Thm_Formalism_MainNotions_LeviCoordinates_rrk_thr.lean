-- Prove2me | Theorems.hex_99.hex_cb.Thm_Formalism_MainNotions_LeviCoordinates_rrk_thr
-- name    : Formalism.MainNotions.LeviCoordinates.rrk_thr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:23:40.939149+00:00
-- url     : https://prove2.me/theorems/99cb3e66-d90b-55b9-b808-508b943d0857
-- title:
--   Levi Coordinates: rrk thr
-- statement:
--   The Levi Coordinates construction uses the rrk thr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L147-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L147-L159

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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

theorem Formalism.MainNotions.LeviCoordinates.rrk_thr (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h2 : X.GapAboveSquareRootThreshold 363) :
    16 * (2 * (X.I.n : ℝ) ^ 2) * Real.sqrt (2 * (X.qq : ℝ)) ≤ X.h / 8 := by sorry
