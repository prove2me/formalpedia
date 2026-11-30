-- Prove2me | Theorems.hex_6e.hex_1c.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_etale_relative_cohomology_iso_of_cone_and_double_cokernel_isos
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.etale_relative_cohomology_iso_of_cone_and_double_cokernel_isos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:01.172636+00:00
-- url     : https://prove2.me/theorems/6e1c9880-d854-5551-8fa8-3f343779f13a
-- title:
--   Exc Sp: etale relative cohomology iso of cone and double cokernel isos
-- statement:
--   The Exc Sp construction uses the etale relative cohomology iso of cone and double cokernel isos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean#L63-L64

import Definitions.hex_98.hex_1a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPf
import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Pretriangulated
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.etale_relative_cohomology_iso_of_cone_and_double_cokernel_isos (hC : LeafConeCok) (hK : LeafDblCok) : LeafHsRel := by sorry
