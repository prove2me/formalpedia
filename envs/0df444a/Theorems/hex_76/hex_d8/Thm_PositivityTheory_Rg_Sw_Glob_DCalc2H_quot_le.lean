-- Prove2me | Theorems.hex_76.hex_d8.Thm_PositivityTheory_Rg_Sw_Glob_DCalc2H_quot_le
-- name    : PositivityTheory.Rg.Sw.Glob.DCalc2H.quot_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:56.305577+00:00
-- url     : https://prove2.me/theorems/76d8b306-ee46-5189-8dc5-00f05b417ef3
-- title:
--   DCalc2 H: quot le
-- statement:
--   The DCalc2 H construction uses the quot le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/HasDeriv.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/HasDeriv.lean#L19-L28

import Definitions.hex_f4.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcE
import Definitions.hex_a5.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HasDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalc2H
open DCalcH DCalcBH DCalcDH DCalcEH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DCalc2H.quot_le (c : ℝ) (X : Fin n → ℝ) (P : PX m n) (u : Fin m → Fin n → ℂ) (s B : ℝ)
    (hB : ∀ t ∈ Set.Icc (s - 1) (s + 1), ‖fF c X (dil c X P) u t‖ ≤ B) (h : ℝ) (hh : |h| ≤ 1) :
    ‖fF c X P u (s + h) - fF c X P u s‖ ≤ B * |h| := by sorry
