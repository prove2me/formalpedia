-- Prove2me | Theorems.hex_58.hex_78.Thm_LateralTheory_CohomologicalPurity_Hz_stage_ideal
-- name    : LateralTheory.CohomologicalPurity.Hz.stage_ideal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:19.23901+00:00
-- url     : https://prove2.me/theorems/58787b78-473c-5f77-bf7e-c5ed07342d5a
-- title:
--   Hz: stage ideal
-- statement:
--   The Hz construction uses the stage ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStagePf.lean#L48-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStagePf.lean#L48-L78

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_fa.hex_4c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStagePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.stage_ideal {A : Type} [CommRing A] {I : Ideal A} (Δ : Diag A I) (c : Cocone Δ.D) (hc : IsColimit c)
    (η : A →+* c.pt) (hη : ∀ j, (Δ.leg c j).comp (Δ.s j) = η) (j : Δ.J) (x : Δ.D.obj j)
    (hx : Δ.leg c j x ∈ I.map η) : x ∈ I.map (Δ.s j) := by sorry
