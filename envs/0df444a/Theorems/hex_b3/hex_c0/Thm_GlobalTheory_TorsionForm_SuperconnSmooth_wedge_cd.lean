-- Prove2me | Theorems.hex_b3.hex_c0.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_wedge_cd
-- name    : GlobalTheory.TorsionForm.SuperconnSmooth.wedge_cd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:38.328291+00:00
-- url     : https://prove2.me/theorems/b3c07d70-fea4-5b5a-bff5-ff543bd9200d
-- title:
--   Superconn Smooth: wedge cd
-- statement:
--   The Superconn Smooth construction uses the wedge cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean#L18-L25

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.SuperconnSmooth
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}

theorem GlobalTheory.TorsionForm.SuperconnSmooth.wedge_cd {m : ℕ} (i : Fin m) {F : X → Ext m} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun P => wedge i (F P)) U := by sorry
