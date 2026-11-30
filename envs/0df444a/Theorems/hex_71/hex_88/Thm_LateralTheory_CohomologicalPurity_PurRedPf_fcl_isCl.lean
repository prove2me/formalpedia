-- Prove2me | Theorems.hex_71.hex_88.Thm_LateralTheory_CohomologicalPurity_PurRedPf_fcl_isCl
-- name    : LateralTheory.CohomologicalPurity.PurRedPf.fcl_isCl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:42:38.067135+00:00
-- url     : https://prove2.me/theorems/71881fb9-785d-42e1-aad6-d396b2ce2407
-- title:
--   Pur Red Pf: fcl is Cl
-- statement:
--   The Pur Red Pf construction uses the fcl is Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurRedPf.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurRedPf.lean#L54-L56

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_bf.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurRedPf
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
open LateralTheory.CohomologicalPurity.PurRedPf
open PurPf

theorem LateralTheory.CohomologicalPurity.PurRedPf.fcl_isCl (hH : Hyp) (hCl : LeafCl) (d : ℕ) : IsCl d (fcl d) := by sorry
