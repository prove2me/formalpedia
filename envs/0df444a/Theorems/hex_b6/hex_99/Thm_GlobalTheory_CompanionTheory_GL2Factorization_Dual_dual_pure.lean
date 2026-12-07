-- Prove2me | Theorems.hex_b6.hex_99.Thm_GlobalTheory_CompanionTheory_GL2Factorization_Dual_dual_pure
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.Dual.dual_pure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:30.952655+00:00
-- url     : https://prove2.me/theorems/b6993912-aaec-52d5-a04e-43ff5d6a08e0
-- title:
--   Dual: dual pure
-- statement:
--   The Dual construction uses the dual pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualProductWhittakerFactor.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualProductWhittakerFactor.lean#L71-L81

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_40.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualProductWhittakerFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.Dual
local notation "rP" => GroundTheory.Automorphic.GL2Classical.realPart

theorem GlobalTheory.CompanionTheory.GL2Factorization.Dual.dual_pure (Wi : GL (Fin 3) ℝ → ℂ) (Wt : GL (Fin 2) ℝ → ℂ) (Wf : ∀ v : Pl, GL (Fin 3) (Qv v) → ℂ)
    (Wtf : ∀ v : Pl, GL (Fin 2) (Qv v) → ℂ) :
    dualWhittakerAdelicGL3 (GP.pw Wi Wf) = GP.pw (GL2LocalData.dW3R Wi) (fun v => GL2LocalData.dW3 (Wf v)) ∧
      dualWhittakerAdelic (pw2 Wt Wtf) = pw2 (GL2LocalData.dW2R Wt) (fun v => GL2LocalData.dW2 (Wtf v)) := by sorry
