-- Prove2me | Theorems.hex_90.hex_c4.Thm_GlobalTheory_CompanionTheory_MirPair_continuous_leviMir
-- name    : GlobalTheory.CompanionTheory.MirPair.continuous_leviMir
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:32:00.532264+00:00
-- url     : https://prove2.me/theorems/90c401fd-8d60-5eef-bf42-4a7f9801d063
-- title:
--   Mir Pair: continuous levi Mir
-- statement:
--   The Mir Pair construction uses the continuous levi Mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothVectorFixedSmallShear.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothVectorFixedSmallShear.lean#L13-L24

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_25.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedSmallShear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.MirPair.continuous_leviMir (m : ℕ) : Continuous (levi k m) := by sorry
