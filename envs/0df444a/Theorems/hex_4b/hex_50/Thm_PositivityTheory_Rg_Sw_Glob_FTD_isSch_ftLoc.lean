-- Prove2me | Theorems.hex_4b.hex_50.Thm_PositivityTheory_Rg_Sw_Glob_FTD_isSch_ftLoc
-- name    : PositivityTheory.Rg.Sw.Glob.FTD.isSch_ftLoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:33:27.366563+00:00
-- url     : https://prove2.me/theorems/4b50e0a2-2cf0-5081-936e-23deb4793f7e
-- title:
--   FTD: is Sch ft Loc
-- statement:
--   The FTD construction uses the is Sch ft Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L115-L124

import Definitions.hex_25.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocalL2IsometryAlt
import Definitions.hex_b0.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReTraceEq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.Rg.Sw.Glob.FTD.isSch_ftLoc (ε : Fin m → Bool) (t : ℝ) (ht : t ≠ 0) (κ : ℂ) (f : (Fin m → Fin n → ℂ) → ℂ) (hf : IsSch f) :
    IsSch (fun u => κ * ftLoc ε t f u) := by sorry
