-- Prove2me | Theorems.hex_75.hex_d2.Thm_LateralTheory_CohomologicalPurity_off_mul
-- name    : LateralTheory.CohomologicalPurity.off_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:44:04.442126+00:00
-- url     : https://prove2.me/theorems/75d245d0-1562-5b83-8517-ebd44fd0a4b4
-- title:
--   Cohomological Purity: off mul
-- statement:
--   The Cohomological Purity construction uses the off mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L29-L33

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.off_mul (A : Type) [CommRing A] (I1 I2 : Ideal A) : off A (I1 * I2) = off A I1 ⊓ off A I2 := by sorry
