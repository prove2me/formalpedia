-- Prove2me | Theorems.hex_56.hex_6c.Thm_GlobalTheory_Mem_Lift_WeylAction_sum_blk
-- name    : GlobalTheory.Mem.Lift.WeylAction.sum_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:47.010103+00:00
-- url     : https://prove2.me/theorems/566cae96-41a9-59cd-9daf-54a56a179d66
-- title:
--   Weyl Action: sum blk
-- statement:
--   The Weyl Action construction uses the sum blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaKernelLieActionThroughWeylAlgebra.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaKernelLieActionThroughWeylAlgebra.lean#L26-L39

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_f9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCcrOperatorsThetaFunctionsStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.WeylAction
open GlobalTheory.RealWeil
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}

theorem GlobalTheory.Mem.Lift.WeylAction.sum_blk {A : Type} [AddCommGroup A] [Module ℂ A] (b : O → Matrix (Fin m) (Fin m) ℂ)
    (a : O → Matrix (Fin n) (Fin n) ℂ) (τ : O) (h : ∀ τ', τ' ≠ τ → b τ' = 0 ∨ a τ' = 0)
    (y : (Fin m × Fin n) × O → (Fin m × Fin n) × O → A) :
    ∑ k, ∑ l, blk b a k l • y k l =
      ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, (b τ p.1 q.1 * a τ q.2 p.2) • y (p, τ) (q, τ) := by sorry
