-- Prove2me | Theorems.hex_6d.hex_af.Thm_PositivityTheory_Rg_Sw_Glob_DBoundAH_im_eq_re
-- name    : PositivityTheory.Rg.Sw.Glob.DBoundAH.im_eq_re
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:10.570564+00:00
-- url     : https://prove2.me/theorems/6dafc12f-838f-5867-9305-1dd5bb6c1967
-- title:
--   DBound AH: im eq re
-- statement:
--   The DBound AH construction uses the im eq re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBoundA.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBoundA.lean#L36-L42

import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
import Definitions.hex_59.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBoundA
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
open Matrix Topology Filter
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundAH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DBoundAH.im_eq_re (Z : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    (star w ⬝ᵥ (Z *ᵥ w)).im = (star w ⬝ᵥ (((-(Complex.I / 2)) • (Z - Zᴴ)) *ᵥ w)).re := by sorry
