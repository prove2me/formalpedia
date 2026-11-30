-- Prove2me | Theorems.hex_4e.hex_6b.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_low_stable
-- name    : GlobalTheory.CompanionTheory.RealCount.SpinMap.low_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:31:41.57781+00:00
-- url     : https://prove2.me/theorems/4e6b422e-cad2-516f-a256-ef052e520c89
-- title:
--   Spin Map: low stable
-- statement:
--   The Spin Map construction uses the low stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L61-L72

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpanStatement
import Definitions.hex_03.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinMap
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RealCount.SpinMap.low_stable (T : Fin n → Fin n → Module.End ℂ V) (q : V) {x y : Fin n} (hxy : y < x) {r : V}
    (hr : r ∈ LinearMap.range (lowL T q)) : T x y r ∈ LinearMap.range (lowL T q) := by sorry
