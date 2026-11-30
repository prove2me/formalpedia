-- Prove2me | Theorems.hex_86.hex_3d.Thm_GlobalTheory_TorsionForm_FibreSq_fderiv_vert_eq_zero
-- name    : GlobalTheory.TorsionForm.FibreSq.fderiv_vert_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:28:34.840455+00:00
-- url     : https://prove2.me/theorems/863dcc01-7e6e-5531-b091-44a42be396f0
-- title:
--   Fibre Sq: fderiv vert eq zero
-- statement:
--   The Fibre Sq construction uses the fderiv vert eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean#L269-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean#L269-L280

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.FibreSq.fderiv_vert_eq_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Pt E g → W}
    {b : E} {x : W} (hf : ∀ y, f (b, y) = x) {z : Fin g → ℂ} (hd : DifferentiableAt ℝ f (b, z))
    {w : Pt E g} (hw : w.1 = 0) : fderiv ℝ f (b, z) w = 0 := by sorry
