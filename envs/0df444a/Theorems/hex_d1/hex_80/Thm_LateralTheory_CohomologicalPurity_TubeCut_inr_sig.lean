-- Prove2me | Theorems.hex_d1.hex_80.Thm_LateralTheory_CohomologicalPurity_TubeCut_inr_sig
-- name    : LateralTheory.CohomologicalPurity.TubeCut.inr_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:59:40.381048+00:00
-- url     : https://prove2.me/theorems/d180b6b0-6e63-5338-b1a7-05a95e2c8641
-- title:
--   Tube Cut: inr sig
-- statement:
--   The Tube Cut construction uses the inr sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPf.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPf.lean#L36-L36

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_0c.hex_d1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcIdentPf
import Definitions.hex_36.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChPushPf
import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {P' P : Arrow Spc} (φ : P' ⟶ P)

theorem LateralTheory.CohomologicalPurity.TubeCut.inr_sig : dbl.inr (QQ φ) ≫ sig φ = rr φ ≫ jj φ := by sorry
