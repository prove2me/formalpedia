-- Prove2me | Theorems.hex_51.hex_31.Thm_GlobalTheory_CompanionTheory_MirStable_isAddHaar_piHaar
-- name    : GlobalTheory.CompanionTheory.MirStable.isAddHaar_piHaar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:40:03.167838+00:00
-- url     : https://prove2.me/theorems/51316b40-97a3-5c54-b8b7-542a41e9e269
-- title:
--   Mir Stable: is Add Haar pi Haar
-- statement:
--   The Mir Stable construction uses the is Add Haar pi Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormIntDilatedConst.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormIntDilatedConst.lean#L36-L40

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_8a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetIntegralInvMulVec
import Definitions.hex_83.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientContinuous
import Definitions.hex_0c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormIntDilatedConst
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
open GlobalTheory.CompanionTheory.MirPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirStable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]

theorem GlobalTheory.CompanionTheory.MirStable.isAddHaar_piHaar (m : ℕ) : (piHaar ν m).IsAddHaarMeasure := by sorry
