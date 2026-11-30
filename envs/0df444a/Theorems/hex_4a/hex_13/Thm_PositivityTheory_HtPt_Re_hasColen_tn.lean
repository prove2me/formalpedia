-- Prove2me | Theorems.hex_4a.hex_13.Thm_PositivityTheory_HtPt_Re_hasColen_tn
-- name    : PositivityTheory.HtPt.Re.hasColen_tn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:53.296542+00:00
-- url     : https://prove2.me/theorems/4a13b71f-ab54-5eb3-9530-e80ffc42ad78
-- title:
--   Re: has Colen tn
-- statement:
--   The Re construction uses the has Colen tn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReProd.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReProd.lean#L50-L56

import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix Kronecker
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem PositivityTheory.HtPt.Re.hasColen_tn {v : Valuation C NNReal} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {M : Submodule R (X → C)} {M' : Submodule R (Y → C)} {c c' : NNReal}
    (h : HasColen R v M c) (h' : HasColen R v M' c') :
    HasColen R v (tn M M') (c ^ Fintype.card Y * c' ^ Fintype.card X) := by sorry
