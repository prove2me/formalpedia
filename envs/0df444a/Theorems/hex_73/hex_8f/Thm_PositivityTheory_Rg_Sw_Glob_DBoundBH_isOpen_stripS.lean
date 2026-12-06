-- Prove2me | Theorems.hex_73.hex_8f.Thm_PositivityTheory_Rg_Sw_Glob_DBoundBH_isOpen_stripS
-- name    : PositivityTheory.Rg.Sw.Glob.DBoundBH.isOpen_stripS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:45:53.332122+00:00
-- url     : https://prove2.me/theorems/738f9286-05fc-571e-8c92-45514862868c
-- title:
--   DBound BH: is Open strip S
-- statement:
--   The DBound BH construction uses the is Open strip S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBoundB.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBoundB.lean#L24-L28

import Definitions.hex_59.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBoundA
import Definitions.hex_eb.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBoundB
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
open PositivityTheory.Rg.Sw.Glob.DBoundBH
open DBoundH DBoundAH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DBoundBH.isOpen_stripS (X : Fin n → ℝ) : IsOpen (stripS X) := by sorry
