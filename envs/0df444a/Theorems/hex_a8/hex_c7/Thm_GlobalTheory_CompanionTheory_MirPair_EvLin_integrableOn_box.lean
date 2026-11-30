-- Prove2me | Theorems.hex_a8.hex_c7.Thm_GlobalTheory_CompanionTheory_MirPair_EvLin_integrableOn_box
-- name    : GlobalTheory.CompanionTheory.MirPair.EvLin.integrableOn_box
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:29:06.717286+00:00
-- url     : https://prove2.me/theorems/a8c7c597-2083-5e8a-92ab-c43aba4ba33d
-- title:
--   Ev Lin: integrable On box
-- statement:
--   The Ev Lin construction uses the integrable On box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicEvaluationLinear.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicEvaluationLinear.lean#L38-L48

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
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.CompanionTheory.MirPair.EvLin.integrableOn_box (ν : Measure k) [ν.IsAddHaarMeasure] (ψ : AddChar k Circle)
    (T : Representation ℂ (Mir k (n + 1)) V) (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ)
    (hψ : Continuous ψ) (hT : IsSmooth T) (v : V) (v' : V') (t : kˣ) :
    IntegrableOn (fun x => wt ψ n x * coef T B v v' x) (box (n + 1) t : Set (Fin (n + 1) → k))
      (piHaar ν (n + 1)) := by sorry
