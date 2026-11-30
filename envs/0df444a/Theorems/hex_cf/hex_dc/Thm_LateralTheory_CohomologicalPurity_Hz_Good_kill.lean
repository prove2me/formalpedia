-- Prove2me | Theorems.hex_cf.hex_dc.Thm_LateralTheory_CohomologicalPurity_Hz_Good_kill
-- name    : LateralTheory.CohomologicalPurity.Hz.Good.kill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:12.191983+00:00
-- url     : https://prove2.me/theorems/cfdc830c-c85b-5647-bdda-54a1da8c95f7
-- title:
--   Good: kill
-- statement:
--   The Good construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStagePf.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStagePf.lean#L12-L21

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

theorem LateralTheory.CohomologicalPurity.Hz.Good.kill {A S : Type} [CommRing A] [CommRing S] {φ : A →+* S} {I : Ideal A}
    (ψ : S →+* A ⧸ I) (hψ : ψ.comp φ = Ideal.Quotient.mk I) : ∀ y ∈ I.map φ, ψ y = 0 := by sorry
