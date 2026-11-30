-- Prove2me | Theorems.hex_c2.hex_8f.Thm_LateralTheory_CohomologicalPurity_Cl_etale_discrete_presheaf_cocycle_normalization_holds
-- name    : LateralTheory.CohomologicalPurity.Cl.etale_discrete_presheaf_cocycle_normalization_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:57:08.257648+00:00
-- url     : https://prove2.me/theorems/c28f68e0-24ca-50b0-9908-64befb08ed14
-- title:
--   Cl: etale discrete presheaf cocycle normalization holds
-- statement:
--   The Cl construction uses the etale discrete presheaf cocycle normalization holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscNrmPf.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscNrmPf.lean#L68-L81

import Definitions.hex_f1.hex_7a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscPf
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_6c.hex_bc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscNrmPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
open DiscNrmPf

theorem LateralTheory.CohomologicalPurity.Cl.etale_discrete_presheaf_cocycle_normalization_holds : LeafDiscNrm := by sorry
