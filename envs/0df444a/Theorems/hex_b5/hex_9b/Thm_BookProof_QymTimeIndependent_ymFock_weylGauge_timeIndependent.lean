-- Prove2me | Theorems.hex_b5.hex_9b.Thm_BookProof_QymTimeIndependent_ymFock_weylGauge_timeIndependent
-- name    : BookProof.QymTimeIndependent.ymFock_weylGauge_timeIndependent
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-08T20:49:07.984114+00:00
-- url     : https://prove2.me/theorems/b59bdbae-3cd5-4000-bf58-d111ef28542b
-- title:
--   `BookProof.QymTimeIndependent.ymFock_weylGauge_timeIndependent` : (∀ x : finiteModeDomain (coreBasis e), quadForm (ymHamiltonian (coreRepBasis e) fabc) x = 1 / 2 * (∑ m, ‖((piOps (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQymTimeIndependentFlow`.
--
--   `BookProof.QymTimeIndependent.ymFock_weylGauge_timeIndependent` : (∀ x : finiteModeDomain (coreBasis e), quadForm (ymHamiltonian (coreRepBasis e) fabc) x = 1 / 2 * (∑ m, ‖((piOps (coreRepBasis e) m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2) + 1 / 2 * ∑ m, ‖((magOps (coreRepBasis e) fabc m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2) ∧ ∃ T : UnboundedSelfAdjoint Fock, IsSelfAdjointExtension (dGammaOp (ymFockCol e fabc)) T.op ∧ (∀ t s : ℝ, prop T t s = T.stoneU (t - s)) ∧ (∀ (t s : ℝ) (x : Fock), ‖prop T t s x‖ = ‖x‖) ∧ (∀ (t s r : ℝ) (x : Fock), prop T t s (prop T s r x) = prop T t r x) ∧ (∀ t s u : ℝ, prop T (t + u) (s + u) = prop T t s) ∧ (∀ y : ℝ → Fock, IsSchrodingerSolution T y → ∀ t s : ℝ, y t = prop T t s (y s))
--
--   Formalization note: Lean 4 identifier `BookProof.QymTimeIndependent.ymFock_weylGauge_timeIndependent`.

-- Generated from ChapterQymTimeIndependentFlow.lean — theorem BookProof.QymTimeIndependent.ymFock_weylGauge_timeIndependent
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_37.hex_44.Def_ChapterSirkSingleTimeShift
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_26.hex_ed.Def_ChapterFiniteSectionSingleTime
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_07.hex_1b.Def_ChapterQymTimeIndependentFlow
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_07.hex_1b.Def_ChapterQymTimeIndependentFlow
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.EsaClosure
open BookProof.FockSecondQuantization
open BookProof.HermiteGalerkin
open BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsHermite
open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HashimotoShiftInvert BookProof.SirkSingleTime BookProof.QgTimeIndependent
open BookProof.FiniteSectionSingleTime BookProof.YangMillsFriedrichs
open BookProof.FockSecondQuantization BookProof.QgCouplingDGammaSum
open BookProof.YangMillsHermite BookProof.HermiteGalerkin BookProof.HermiteProductCore
open BookProof.NavierStokesFlow

noncomputable section

variable (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)

theorem BookProof.QymTimeIndependent.ymFock_weylGauge_timeIndependent :
    (∀ x : finiteModeDomain (coreBasis e),
        quadForm (ymHamiltonian (coreRepBasis e) fabc) x
          = 1 / 2 * (∑ m, ‖((piOps (coreRepBasis e) m x : finiteModeDomain (coreBasis e)) :
              L2d 99)‖ ^ 2)
            + 1 / 2 * ∑ m, ‖((magOps (coreRepBasis e) fabc m x :
                finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2) ∧
      ∃ T : UnboundedSelfAdjoint Fock,
        IsSelfAdjointExtension (dGammaOp (ymFockCol e fabc)) T.op ∧
          (∀ t s : ℝ, prop T t s = T.stoneU (t - s)) ∧
          (∀ (t s : ℝ) (x : Fock), ‖prop T t s x‖ = ‖x‖) ∧
          (∀ (t s r : ℝ) (x : Fock), prop T t s (prop T s r x) = prop T t r x) ∧
          (∀ t s u : ℝ, prop T (t + u) (s + u) = prop T t s) ∧
          (∀ y : ℝ → Fock, IsSchrodingerSolution T y → ∀ t s : ℝ, y t = prop T t s (y s)) := by sorry
