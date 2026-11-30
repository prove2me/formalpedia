-- Prove2me | Theorems.hex_6b.hex_f3.Thm_LateralTheory_E_BaseIntPf_gen_spec
-- name    : LateralTheory.E.BaseIntPf.gen_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:43.339832+00:00
-- url     : https://prove2.me/theorems/6bf3844f-91c2-53c5-beb1-10e8e6907fdb
-- title:
--   Base Int Pf: gen spec
-- statement:
--   The Base Int Pf construction uses the gen spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseIntPf.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseIntPf.lean#L25-L33

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_77.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_BaseIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology
open LateralTheory LateralTheory.E LateralTheory.E.BaseIntPf

theorem LateralTheory.E.BaseIntPf.gen_spec {Z S : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace S] (c : Z ⟶ S) [IsDominant c] (x : S) :
    c.base (genericPoint Z) ⤳ x := by sorry
