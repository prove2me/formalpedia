-- Prove2me | Theorems.hex_c6.hex_98.Thm_PositivityTheory_Rg_Sw_Glob_DCalc2H_hasDeriv
-- name    : PositivityTheory.Rg.Sw.Glob.DCalc2H.hasDeriv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:20:18.902716+00:00
-- url     : https://prove2.me/theorems/c6983aee-0303-5d23-b443-37f7a57d6317
-- title:
--   DCalc2 H: has Deriv
-- statement:
--   The DCalc2 H construction uses the has Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/HasDeriv.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/HasDeriv.lean#L15-L17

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

theorem PositivityTheory.Rg.Sw.Glob.DCalc2H.hasDeriv (c : ℝ) (X : Fin n → ℝ) (P : PX m n) (u : Fin m → Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun t => fF c X P u t) (fF c X (dil c X P) u t) t := by sorry
