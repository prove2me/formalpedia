-- Prove2me | Theorems.hex_89.hex_96.Thm_LateralTheory_CohomologicalPurity_TubeCut_EtaleAugInj_of_augInjAt
-- name    : LateralTheory.CohomologicalPurity.TubeCut.EtaleAugInj_of_augInjAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:25.407432+00:00
-- url     : https://prove2.me/theorems/899621e3-5b27-5a3b-9aff-e999addaf5f4
-- title:
--   Tube Cut: Etale Aug Inj of aug Inj At
-- statement:
--   The Tube Cut construction uses the Etale Aug Inj of aug Inj At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugInjPf.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugInjPf.lean#L50-L50

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.EtaleAugInj_of_augInjAt (ha : EtaleAugInjAt) : LeafAugInj := by sorry
