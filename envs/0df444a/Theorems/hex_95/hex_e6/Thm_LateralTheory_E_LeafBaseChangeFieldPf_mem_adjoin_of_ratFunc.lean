-- Prove2me | Theorems.hex_95.hex_e6.Thm_LateralTheory_E_LeafBaseChangeFieldPf_mem_adjoin_of_ratFunc
-- name    : LateralTheory.E.LeafBaseChangeFieldPf.mem_adjoin_of_ratFunc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:07.263451+00:00
-- url     : https://prove2.me/theorems/95e69e3f-ef0b-5fdb-b34f-0771dbdb6648
-- title:
--   Leaf Base Change Field Pf: mem adjoin of rat Func
-- statement:
--   The Leaf Base Change Field Pf construction uses the mem adjoin of rat Func property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBaseChangeFieldPf.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBaseChangeFieldPf.lean#L29-L38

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

theorem LateralTheory.E.LeafBaseChangeFieldPf.mem_adjoin_of_ratFunc {G L : Type} [Field G] [Field L] [Algebra (RatFunc G) L] [Algebra G L]
    [IsScalarTower G (RatFunc G) L] (x : RatFunc G) :
    algebraMap (RatFunc G) L x ∈ G⟮algebraMap (RatFunc G) L RatFunc.X⟯ := by sorry
