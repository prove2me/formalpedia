-- Prove2me | Theorems.hex_c5.hex_e2.Thm_LateralTheory_CohomologicalPurity_ZlocPf_rangeU
-- name    : LateralTheory.CohomologicalPurity.ZlocPf.rangeU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:40.061318+00:00
-- url     : https://prove2.me/theorems/c5e2b811-17a8-5f07-b3af-8293d163a19a
-- title:
--   Zloc Pf: range U
-- statement:
--   The Zloc Pf construction uses the range U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZlocPf.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZlocPf.lean#L69-L75

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6d.hex_06.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZlocPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZlocPf

theorem LateralTheory.CohomologicalPurity.ZlocPf.rangeU {X : Scheme.{0}} (U : X.Opens) {V W : X.Opens} (h : V ≤ W) :
    Set.range ((V.ι ⁻¹ᵁ U).ι ≫ X.homOfLE h) ⊆ Set.range (W.ι ⁻¹ᵁ U).ι := by sorry
