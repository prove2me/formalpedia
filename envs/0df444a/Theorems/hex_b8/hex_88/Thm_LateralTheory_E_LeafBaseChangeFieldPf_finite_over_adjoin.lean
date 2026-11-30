-- Prove2me | Theorems.hex_b8.hex_88.Thm_LateralTheory_E_LeafBaseChangeFieldPf_finite_over_adjoin
-- name    : LateralTheory.E.LeafBaseChangeFieldPf.finite_over_adjoin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:13.063403+00:00
-- url     : https://prove2.me/theorems/b88890a3-0340-591b-99d1-8c0fa8745997
-- title:
--   Leaf Base Change Field Pf: finite over adjoin
-- statement:
--   The Leaf Base Change Field Pf construction uses the finite over adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBaseChangeFieldPf.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBaseChangeFieldPf.lean#L48-L56

import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_bf.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafBaseChangeFieldPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open LateralTheory LateralTheory.E LateralTheory.E.LeafBaseChangeFieldPf

theorem LateralTheory.E.LeafBaseChangeFieldPf.finite_over_adjoin {G L : Type} [Field G] [Field L] [Algebra (RatFunc G) L] [Algebra G L]
    [IsScalarTower G (RatFunc G) L] [Module.Finite (RatFunc G) L] :
    FiniteDimensional G⟮algebraMap (RatFunc G) L RatFunc.X⟯ L := by sorry
