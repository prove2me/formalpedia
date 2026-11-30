-- Prove2me | Theorems.hex_94.hex_c2.Thm_LateralTheory_E_LeafKumCut_finite_of_exact
-- name    : LateralTheory.E.LeafKumCut.finite_of_exact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:29:44.84512+00:00
-- url     : https://prove2.me/theorems/94c2e455-a9d9-42b1-905b-16697ee3872a
-- title:
--   Leaf Kum Cut: finite of exact
-- statement:
--   The Leaf Kum Cut construction uses the finite of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumCut.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumCut.lean#L25-L37

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumCut

theorem LateralTheory.E.LeafKumCut.finite_of_exact {A M N : Type*} [AddCommGroup A] [AddCommGroup M] [AddCommGroup N] [Finite A]
    (a : A →+ M) (b : M →+ N) (h : Function.Exact a b) (hb : Finite b.range) : Finite M := by sorry
