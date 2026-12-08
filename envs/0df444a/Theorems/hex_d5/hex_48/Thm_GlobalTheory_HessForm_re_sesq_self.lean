-- Prove2me | Theorems.hex_d5.hex_48.Thm_GlobalTheory_HessForm_re_sesq_self
-- name    : GlobalTheory.HessForm.re_sesq_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:04:18.732483+00:00
-- url     : https://prove2.me/theorems/d54889b5-3822-5aa8-bbfa-c16dfff88a43
-- title:
--   Hess Form: re sesq self
-- statement:
--   The Hess Form construction uses the re sesq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L71-L74

import Mathlib
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivApplyEq
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula GlobalTheory.HodgeDomain
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HessForm
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.HessForm.re_sesq_self (B : Fl ι p q →L[ℝ] Fl ι p q →L[ℝ] ℝ) (ξ : Pt ι p q) :
    (sesq B ξ ξ).re = (B (flat ξ) (flat ξ) + B (flat (Complex.I • ξ)) (flat (Complex.I • ξ))) / (4 * Real.pi) := by sorry
