-- Prove2me | Theorems.hex_5e.hex_2b.Thm_PositivityTheory_Rg_Sw_Glob_DecH_mR_mkGR
-- name    : PositivityTheory.Rg.Sw.Glob.DecH.mR_mkGR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:53:03.608016+00:00
-- url     : https://prove2.me/theorems/5e2b85f5-72e7-5933-80a0-05e52284e8d5
-- title:
--   Dec H: m R mk GR
-- statement:
--   The Dec H construction uses the m R mk GR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Decomp.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Decomp.lean#L14-L14

import Definitions.hex_06.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DecompB
import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DecH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DecH.mR_mkGR (M : M2 n) (hu : IsUnit M.det) (hg : InG M) : mR (mkGR M hu hg) = M := by sorry
