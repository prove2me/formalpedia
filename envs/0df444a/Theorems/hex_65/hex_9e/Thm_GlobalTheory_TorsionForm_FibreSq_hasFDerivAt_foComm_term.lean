-- Prove2me | Theorems.hex_65.hex_9e.Thm_GlobalTheory_TorsionForm_FibreSq_hasFDerivAt_foComm_term
-- name    : GlobalTheory.TorsionForm.FibreSq.hasFDerivAt_foComm_term
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:39.840391+00:00
-- url     : https://prove2.me/theorems/659ecd70-83ea-5e0b-8dfc-ee5f1034d8cd
-- title:
--   Fibre Sq: has FDeriv At fo Comm term
-- statement:
--   The Fibre Sq construction uses the has FDeriv At fo Comm term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean#L30-L49

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {V K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype K] {m : ℕ}

theorem GlobalTheory.TorsionForm.FibreSq.hasFDerivAt_foComm_term (c : V → ℂ) (ε : Ext m →L[ℂ] Ext m) (v : V → V) (ρ : V → ℂ)
    (s : V → Ext m) (P : V) (hρ : DifferentiableAt ℝ (fderiv ℝ ρ) P) (hs : DifferentiableAt ℝ s P)
    (hc : DifferentiableAt ℝ c P) (hv : DifferentiableAt ℝ v P) :
    DifferentiableAt ℝ (fun Q => (c Q * fderiv ℝ ρ Q (v Q)) • ε (s Q)) P ∧ ∀ w,
      fderiv ℝ (fun Q => (c Q * fderiv ℝ ρ Q (v Q)) • ε (s Q)) P w =
        (fderiv ℝ c P w * fderiv ℝ ρ P (v P)) • ε (s P) +
        (c P * fderiv ℝ (fderiv ℝ ρ) P w (v P)) • ε (s P) +
        (c P * fderiv ℝ ρ P (fderiv ℝ v P w)) • ε (s P) +
        (c P * fderiv ℝ ρ P (v P)) • ε (fderiv ℝ s P w) := by sorry
