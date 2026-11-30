-- Prove2me | Theorems.hex_bf.hex_99.Thm_LateralTheory_E_LeafLocalExtendPf_existence_of_isProper
-- name    : LateralTheory.E.LeafLocalExtendPf.existence_of_isProper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:06.322342+00:00
-- url     : https://prove2.me/theorems/bf991e66-8955-5b61-a0b8-1acc13eec68a
-- title:
--   Leaf Local Extend Pf: existence of is Proper
-- statement:
--   The Leaf Local Extend Pf construction uses the existence of is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocalExtendPf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocalExtendPf.lean#L16-L20

import Definitions.hex_87.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtendCut
import Definitions.hex_1f.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocalExtendPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafLocalExtendPf

theorem LateralTheory.E.LeafLocalExtendPf.existence_of_isProper {X S : Scheme.{0}} (p : X ⟶ S) [IsProper p] :
    ValuativeCriterion.Existence p := by sorry
