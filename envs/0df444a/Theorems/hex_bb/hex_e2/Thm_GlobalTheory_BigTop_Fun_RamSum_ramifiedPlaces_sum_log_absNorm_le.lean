-- Prove2me | Theorems.hex_bb.hex_e2.Thm_GlobalTheory_BigTop_Fun_RamSum_ramifiedPlaces_sum_log_absNorm_le
-- name    : GlobalTheory.BigTop.Fun.RamSum.ramifiedPlaces_sum_log_absNorm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:04:19.854689+00:00
-- url     : https://prove2.me/theorems/bbe20c1f-d451-520a-95a7-008e9de9de04
-- title:
--   Ram Sum: ramified Places sum log abs Norm le
-- statement:
--   The Ram Sum construction uses the ramified Places sum log abs Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsSeventhEstimate.lean#L70-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsSeventhEstimate.lean#L70-L102

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.RamSum

theorem GlobalTheory.BigTop.Fun.RamSum.ramifiedPlaces_sum_log_absNorm_le {D : D7} {T : Type} {Lc : Formalism.IndefR.Links.LevCh D T} (P : GlobalTheory.ChiGrid.Places Lc) (s : Formalism.BasicNotions.Scale)
    (hg : ∀ j : Fin 2, ((D.host.g j : ℕ) : ℝ) ≤ Real.exp (9 * s.L)) (h1 : (D.host.pde : ℝ) < s.X')
    (h2 : (D.host.pde' : ℝ) < s.X') (h3 : ((GlobalTheory.ChiGrid.q0 D : ℕ) : ℝ) < s.X') :
    ∑ v ∈ P.S0, Real.log (Ideal.absNorm v.asIdeal) ≤ 21 * (D.R.f * Real.log s.b) := by sorry
