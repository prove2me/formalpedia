-- Prove2me | Theorems.hex_af.hex_a5.Thm_PositivityTheory_Rg_Sw_Glob_VacB_mR_mkG
-- name    : PositivityTheory.Rg.Sw.Glob.VacB.mR_mkG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:54:44.197306+00:00
-- url     : https://prove2.me/theorems/afa59f84-2805-57f3-ab10-afab11739cc5
-- title:
--   Vac B: m R mk G
-- statement:
--   The Vac B construction uses the m R mk G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DetNeOfInG.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DetNeOfInG.lean#L33-L33

import Definitions.hex_43.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussSt
import Definitions.hex_b1.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfInG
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacB
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.VacB.mR_mkG (g : M2 n) (h : InG g) : mR (mkG g h) = g := by sorry

attribute [defeq] PositivityTheory.Rg.Sw.Glob.VacB.mR_mkG
