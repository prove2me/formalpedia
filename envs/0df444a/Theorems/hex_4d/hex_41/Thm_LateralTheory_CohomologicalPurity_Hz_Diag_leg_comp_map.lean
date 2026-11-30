-- Prove2me | Theorems.hex_4d.hex_41.Thm_LateralTheory_CohomologicalPurity_Hz_Diag_leg_comp_map
-- name    : LateralTheory.CohomologicalPurity.Hz.Diag.leg_comp_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:24.414698+00:00
-- url     : https://prove2.me/theorems/4d41e2c9-c103-54ba-8670-52fff817d057
-- title:
--   Diag: leg comp map
-- statement:
--   The Diag construction uses the leg comp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafColHensPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafColHensPf.lean#L12-L14

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_8b.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafColHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.Diag.leg_comp_map {A : Type} [CommRing A] {I : Ideal A} (Δ : Diag A I) (c : Cocone Δ.D) {j k : Δ.J}
    (e : j ⟶ k) : (Δ.leg c k).comp (Δ.D.map e).hom = Δ.leg c j := by sorry
