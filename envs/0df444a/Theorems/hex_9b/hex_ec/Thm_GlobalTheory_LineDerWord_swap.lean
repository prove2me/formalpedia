-- Prove2me | Theorems.hex_9b.hex_ec.Thm_GlobalTheory_LineDerWord_swap
-- name    : GlobalTheory.LineDerWord.swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:47.14318+00:00
-- url     : https://prove2.me/theorems/9bec11e0-8dd4-5d54-b402-4e75dc68279b
-- title:
--   Line Der Word: swap
-- statement:
--   The Line Der Word construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L59-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L59-L78

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_44.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LineDerWord

theorem GlobalTheory.LineDerWord.swap (G : ℝ × ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (t₀ : ℝ) :
    HasDerivAt (fun t => deriv (fun s => G (s, t)) 0)
      (deriv (fun s => deriv (fun t' => G (s, t')) t₀) 0) t₀ := by sorry
