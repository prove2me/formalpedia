-- Prove2me | Theorems.hex_52.hex_33.Thm_PositivityTheory_Rg_Sw_Glob_LocInstH_coeff_reP
-- name    : PositivityTheory.Rg.Sw.Glob.LocInstH.coeff_reP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:11:03.100572+00:00
-- url     : https://prove2.me/theorems/52330502-2bf6-5e02-b46a-d7f1d0bbfe81
-- title:
--   Loc Inst H: coeff re P
-- statement:
--   The Loc Inst H construction uses the coeff re P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocInstA.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocInstA.lean#L15-L23

import Definitions.hex_d2.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstSt
import Definitions.hex_4e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstA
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
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LocInstH
variable {σ : Type}

theorem PositivityTheory.Rg.Sw.Glob.LocInstH.coeff_reP (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) : coeff m (reP p) = (coeff m p).re := by sorry
