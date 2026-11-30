-- Prove2me | Theorems.hex_d9.hex_b2.Thm_Formalism_MainNotions_LeviCoordinates_abs_kernel_L2_of_count_and_decay
-- name    : Formalism.MainNotions.LeviCoordinates.abs_kernel_L2_of_count_and_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:17.997897+00:00
-- url     : https://prove2.me/theorems/d9b280d2-925b-527a-bbde-0906254de4a0
-- title:
--   Levi Coordinates: abs kernel L2 of count and decay
-- statement:
--   The Levi Coordinates construction uses the abs kernel L2 of count and decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L82-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L82-L139

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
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
open Classical

theorem Formalism.MainNotions.LeviCoordinates.abs_kernel_L2_of_count_and_decay (X : CData) (hd : RegData X) (hφ : PhiIdem X) {q₀ : ℕ} (hq : ∀ v, q0At X.I v = q₀) {h' B : ℝ}
    (hB : 0 < B) (hthr : 16 * B * Real.sqrt (2 * (q₀ : ℝ)) ≤ h') (hc : ConvDec X q₀ h') (hn : AllCount X B) :
    AbsKernelSquareIntegrable X := by sorry
