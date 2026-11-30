-- Prove2me | Theorems.hex_c1.hex_5b.Thm_LateralTheory_CohomologicalPurity_Hz_good_iso
-- name    : LateralTheory.CohomologicalPurity.Hz.good_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:18.288131+00:00
-- url     : https://prove2.me/theorems/c15bd637-176d-5fe5-9b4d-d7fd37b0146d
-- title:
--   Hz: good iso
-- statement:
--   The Hz construction uses the good iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCompPf.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCompPf.lean#L7-L16

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_de.hex_3c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.good_iso (A S : Type) [CommRing A] [CommRing S] (e : A ≃+* S) (I : Ideal A) : Good (e : A →+* S) I := by sorry
