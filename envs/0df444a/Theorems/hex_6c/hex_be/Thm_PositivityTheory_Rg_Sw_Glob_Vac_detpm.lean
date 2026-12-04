-- Prove2me | Theorems.hex_6c.hex_be.Thm_PositivityTheory_Rg_Sw_Glob_Vac_detpm
-- name    : PositivityTheory.Rg.Sw.Glob.Vac.detpm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:25:59.801484+00:00
-- url     : https://prove2.me/theorems/6cbe62f7-542c-53b0-93eb-9e86f1e16f67
-- title:
--   Vac: detpm
-- statement:
--   The Vac construction uses the detpm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacD.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacD.lean#L56-L58

import Definitions.hex_4c.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacA
import Definitions.hex_2d.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.Vac.detpm (c s : ℝ) (b : Matrix (Fin n) (Fin n) ℂ) :
    (c : ℂ) • 1 - (Complex.I * ((c * s : ℝ) : ℂ)) • b = (c : ℂ) • (1 - (Complex.I * (s : ℂ)) • b) := by sorry
