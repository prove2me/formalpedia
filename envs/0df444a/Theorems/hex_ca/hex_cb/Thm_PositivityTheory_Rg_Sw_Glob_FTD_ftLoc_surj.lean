-- Prove2me | Theorems.hex_ca.hex_cb.Thm_PositivityTheory_Rg_Sw_Glob_FTD_ftLoc_surj
-- name    : PositivityTheory.Rg.Sw.Glob.FTD.ftLoc_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:33:04.968202+00:00
-- url     : https://prove2.me/theorems/cacb4bd2-2445-5c8c-82f4-bd5875e3dd63
-- title:
--   FTD: ft Loc surj
-- statement:
--   The FTD construction uses the ft Loc surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L126-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L126-L143

import Definitions.hex_25.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocalL2IsometryAlt
import Definitions.hex_b0.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Real
open scoped FourierTransform Matrix ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.FTD
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.FTD.ftLoc_surj (ε : Fin m → Bool) (t : ℝ) (ht : t ≠ 0) (g : (Fin m → Fin n → ℂ) → ℂ) (hg : IsSch g) :
    ∃ f, IsSch f ∧ (fun u => ftLoc ε t f u) = g := by sorry
