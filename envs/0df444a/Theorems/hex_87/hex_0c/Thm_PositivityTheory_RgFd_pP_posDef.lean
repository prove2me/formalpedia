-- Prove2me | Theorems.hex_87.hex_0c.Thm_PositivityTheory_RgFd_pP_posDef
-- name    : PositivityTheory.RgFd.pP_posDef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:27.486266+00:00
-- url     : https://prove2.me/theorems/870c1ce4-e55a-5c22-a880-cec84d067f25
-- title:
--   Rg Fd: p P pos Def
-- statement:
--   The Rg Fd construction uses the p P pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/PositiveDefiniteConjugates/PhiCont.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/PositiveDefiniteConjugates/PhiCont.lean#L21-L22

import Definitions.hex_8c.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_PhiMul
import Definitions.hex_39.hex_56.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LocalA
import Definitions.hex_7c.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ContinuousOnFderivPhiP
import Definitions.hex_a9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_PhiCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem PositivityTheory.RgFd.pP_posDef {ε : Fin n → Bool} (g : UJ ε) : (pP (toM g)).PosDef := by sorry
