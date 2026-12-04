-- Prove2me | Theorems.hex_cc.hex_ab.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_mR_mkGR
-- name    : PositivityTheory.Rg.Sw.Glob.DenseP.mR_mkGR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:54:22.958941+00:00
-- url     : https://prove2.me/theorems/ccab9c72-21c5-533f-83ec-ba8009682dbd
-- title:
--   Dense P: m R mk GR
-- statement:
--   The Dense P construction uses the m R mk GR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseD.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseD.lean#L28-L28

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DenseP.mR_mkGR (g : M2 n) (hg : InG g) : mR (mkGR g hg) = g := by sorry

attribute [defeq] PositivityTheory.Rg.Sw.Glob.DenseP.mR_mkGR
