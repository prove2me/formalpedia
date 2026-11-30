-- Prove2me | Theorems.hex_7e.hex_7b.Thm_PositivityTheory_RgFd_phiMul
-- name    : PositivityTheory.RgFd.phiMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:46.159375+00:00
-- url     : https://prove2.me/theorems/7e7be3d5-ca16-5e6b-8e27-791380eda907
-- title:
--   Rg Fd: phi Mul
-- statement:
--   The Rg Fd construction uses the phi Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/PositiveDefiniteConjugates/PhiMul.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/PositiveDefiniteConjugates/PhiMul.lean#L40-L53

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_84.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiFacts
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_8c.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_PhiMul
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

theorem PositivityTheory.RgFd.phiMul : PhiMul := by sorry
