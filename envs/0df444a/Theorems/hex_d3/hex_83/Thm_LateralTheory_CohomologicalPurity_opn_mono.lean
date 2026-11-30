-- Prove2me | Theorems.hex_d3.hex_83.Thm_LateralTheory_CohomologicalPurity_opn_mono
-- name    : LateralTheory.CohomologicalPurity.opn_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:32:18.012119+00:00
-- url     : https://prove2.me/theorems/d383efb4-b1a8-5ca0-9dd7-22c9661be830
-- title:
--   Cohomological Purity: opn mono
-- statement:
--   The Cohomological Purity construction uses the opn mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsContPf.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsContPf.lean#L35-L38

import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf
import Definitions.hex_c6.hex_4a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPf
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

theorem LateralTheory.CohomologicalPurity.opn_mono {X : Scheme.{0}} (U : X.Opens) : Mono (opn U).hom := by sorry
