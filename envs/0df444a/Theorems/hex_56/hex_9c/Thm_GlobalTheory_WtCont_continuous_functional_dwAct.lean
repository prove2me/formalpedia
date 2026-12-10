-- Prove2me | Theorems.hex_56.hex_9c.Thm_GlobalTheory_WtCont_continuous_functional_dwAct
-- name    : GlobalTheory.WtCont.continuous_functional_dwAct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:11:32.460674+00:00
-- url     : https://prove2.me/theorems/569c028e-2c00-51b7-9e08-02d336ce16ec
-- title:
--   Wt Cont: continuous functional dw Act
-- statement:
--   The Wt Cont construction uses the continuous functional dw Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightModuleFiniteContinuous.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightModuleFiniteContinuous.lean#L16-L40

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_2a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfColW
import Definitions.hex_a7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleFiniteContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.WtCont

theorem GlobalTheory.WtCont.continuous_functional_dwAct (n : ℕ) (f : MvPolynomial (Fin n × Fin n) ℂ) :
    ∀ ψ : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] ℂ,
      Continuous fun g : GL (Fin n) ℂ => ψ (Formalism.UG.dwAct ℂ n n g f) := by sorry
