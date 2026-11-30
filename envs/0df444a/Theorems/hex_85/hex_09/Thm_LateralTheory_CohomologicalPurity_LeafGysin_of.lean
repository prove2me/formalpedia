-- Prove2me | Theorems.hex_85.hex_09.Thm_LateralTheory_CohomologicalPurity_LeafGysin_of
-- name    : LateralTheory.CohomologicalPurity.LeafGysin_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:29:07.705901+00:00
-- url     : https://prove2.me/theorems/850916c7-acd1-4ae3-bb12-737d3420da39
-- title:
--   Cohomological Purity: Leaf Gysin of
-- statement:
--   The Cohomological Purity construction uses the Leaf Gysin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L65-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L65-L143

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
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
open LateralTheory LateralTheory.CohomologicalPurity
open GysinPf

theorem LateralTheory.CohomologicalPurity.LeafGysin_of (hBd : LeafBd) (hPur : LeafPur) : LeafGysin := by sorry
