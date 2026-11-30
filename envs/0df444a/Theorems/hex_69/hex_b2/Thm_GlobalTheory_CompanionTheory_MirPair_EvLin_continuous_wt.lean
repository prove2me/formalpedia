-- Prove2me | Theorems.hex_69.hex_b2.Thm_GlobalTheory_CompanionTheory_MirPair_EvLin_continuous_wt
-- name    : GlobalTheory.CompanionTheory.MirPair.EvLin.continuous_wt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:28:53.254699+00:00
-- url     : https://prove2.me/theorems/69b2d243-8fa9-5d1b-8e3e-51f80e796c80
-- title:
--   Ev Lin: continuous wt
-- statement:
--   The Ev Lin construction uses the continuous wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicEvaluationLinear.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicEvaluationLinear.lean#L33-L34

import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_d4.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicEvaluationLinear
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.MirPair.EvLin
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.CompanionTheory.MirPair.EvLin.continuous_wt (ψ : AddChar k Circle) (hψ : Continuous ψ) (n : ℕ) : Continuous (wt ψ n) := by sorry
