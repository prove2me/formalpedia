-- Prove2me | Theorems.hex_8e.hex_b4.Thm_LateralTheory_CohomologicalPurity_TubeCut_exc_iso
-- name    : LateralTheory.CohomologicalPurity.TubeCut.exc_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:24.663467+00:00
-- url     : https://prove2.me/theorems/8eb425c8-f35b-5486-8c08-e82f340bcc11
-- title:
--   Tube Cut: exc iso
-- statement:
--   The Tube Cut construction uses the exc iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocHenPf.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocHenPf.lean#L15-L18

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_2c.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocHenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.exc_iso (q : ℕ) {P' P : Arrow Spc} (e : P' ≅ P) : Exc q e.hom := by sorry
