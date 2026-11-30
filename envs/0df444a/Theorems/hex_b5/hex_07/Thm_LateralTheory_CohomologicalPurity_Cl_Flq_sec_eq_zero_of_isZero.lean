-- Prove2me | Theorems.hex_b5.hex_07.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_sec_eq_zero_of_isZero
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.sec_eq_zero_of_isZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:52.459279+00:00
-- url     : https://prove2.me/theorems/b507d7be-17c8-5a45-aa0f-4da3c43480cb
-- title:
--   Flq: sec eq zero of is Zero
-- statement:
--   The Flq construction uses the sec eq zero of is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZeroPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZeroPf.lean#L8-L12

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_c2.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq

theorem LateralTheory.CohomologicalPurity.Cl.Flq.sec_eq_zero_of_isZero {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} (hG : IsZero G) (a : Sec G X) :
    a = 0 := by sorry
