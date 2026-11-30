-- Prove2me | Theorems.hex_58.hex_bd.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_glRep_diag
-- name    : PositivityTheory.RgHe3.CompactOperatorsAlt.glRep_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:28:59.8069+00:00
-- url     : https://prove2.me/theorems/58bdb2e2-f969-5016-9c53-97fcb1f2b95c
-- title:
--   Compact Operators Alt: gl Rep diag
-- statement:
--   The Compact Operators Alt construction uses the gl Rep diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean#L40-L47

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem PositivityTheory.RgHe3.CompactOperatorsAlt.glRep_diag {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) (a c : Fin n) :
    E c c * E a a = E a a * E c c := by sorry
