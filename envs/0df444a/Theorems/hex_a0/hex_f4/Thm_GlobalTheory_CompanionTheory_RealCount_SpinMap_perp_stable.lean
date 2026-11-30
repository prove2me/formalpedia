-- Prove2me | Theorems.hex_a0.hex_f4.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_perp_stable
-- name    : GlobalTheory.CompanionTheory.RealCount.SpinMap.perp_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:31:41.67277+00:00
-- url     : https://prove2.me/theorems/a0f428ff-b3ca-596b-990b-248f130debe2
-- title:
--   Spin Map: perp stable
-- statement:
--   The Spin Map construction uses the perp stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L206-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L206-L211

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
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RealCount.SpinMap.perp_stable (M : Matrix ι ι ℂ) (R : Submodule ℂ (ι → ℂ)) (h : ∀ r ∈ R, Mᴴ *ᵥ r ∈ R)
    {k : ι → ℂ} (hk : k ∈ perp R) : M *ᵥ k ∈ perp R := by sorry
