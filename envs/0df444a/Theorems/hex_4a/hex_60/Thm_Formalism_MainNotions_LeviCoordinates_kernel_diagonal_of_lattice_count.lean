-- Prove2me | Theorems.hex_4a.hex_60.Thm_Formalism_MainNotions_LeviCoordinates_kernel_diagonal_of_lattice_count
-- name    : Formalism.MainNotions.LeviCoordinates.kernel_diagonal_of_lattice_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:20.297381+00:00
-- url     : https://prove2.me/theorems/4a6094f7-8d04-52b3-b664-739253b45a3c
-- title:
--   Levi Coordinates: kernel diagonal of lattice count
-- statement:
--   The Levi Coordinates construction uses the kernel diagonal of lattice count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L141-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L141-L145

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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

theorem Formalism.MainNotions.LeviCoordinates.kernel_diagonal_of_lattice_count (D : Formalism.BasicNotions.D7) (hloc : LocalProjectorRealPlace D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (h1 : X.GapAboveThreeHalvesPower) (hu : UnimodA X) {h' B : ℝ} (hB : 0 < B) (hthr : 16 * B * Real.sqrt (2 * (X.qq : ℝ)) ≤ h')
    (hc : ConvDec X X.qq h') (hn : AllCount X B) : X.KernelDiag := by sorry
