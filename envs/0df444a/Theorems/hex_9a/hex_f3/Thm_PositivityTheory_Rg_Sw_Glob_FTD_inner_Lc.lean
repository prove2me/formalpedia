-- Prove2me | Theorems.hex_9a.hex_f3.Thm_PositivityTheory_Rg_Sw_Glob_FTD_inner_Lc
-- name    : PositivityTheory.Rg.Sw.Glob.FTD.inner_Lc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:32:06.242491+00:00
-- url     : https://prove2.me/theorems/9af311f6-b069-50d9-b23b-4a93732d3acb
-- title:
--   FTD: inner Lc
-- statement:
--   The FTD construction uses the inner Lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L38-L45

import Definitions.hex_25.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocalL2IsometryAlt
import Definitions.hex_b0.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReTraceEq
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem PositivityTheory.Rg.Sw.Glob.FTD.inner_Lc (y v : Fin m → Fin n → ℂ) :
    inner ℝ (Lc y) (Lc v) = ∑ a, ∑ j, ((starRingEnd ℂ) (v a j) * y a j).re := by sorry
