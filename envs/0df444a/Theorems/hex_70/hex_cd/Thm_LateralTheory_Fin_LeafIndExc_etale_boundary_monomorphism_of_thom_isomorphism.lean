-- Prove2me | Theorems.hex_70.hex_cd.Thm_LateralTheory_Fin_LeafIndExc_etale_boundary_monomorphism_of_thom_isomorphism
-- name    : LateralTheory.Fin.LeafIndExc.etale_boundary_monomorphism_of_thom_isomorphism
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:00:48.426075+00:00
-- url     : https://prove2.me/theorems/70cd49bd-0d93-5baa-98a6-73c71f61fa38
-- title:
--   Leaf Ind Exc: etale boundary monomorphism of thom isomorphism
-- statement:
--   The Leaf Ind Exc construction uses the etale boundary monomorphism of thom isomorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafIndExc.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafIndExc.lean#L22-L23

import Definitions.hex_7e.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMonoPf
import Definitions.hex_e0.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_PresSheafify
import Definitions.hex_f0.hex_ea.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGoodPf
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Definitions.hex_74.hex_2b.Def_Development_EtaleCohomology_CohomologicalPurity_FreePMapMk
import Definitions.hex_c1.hex_14.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgHomPf
import Definitions.hex_e2.hex_ca.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgPf
import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_0c.hex_d1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcIdentPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_fc.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokInjPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Definitions.hex_51.hex_3e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSurjGeoPf
import Definitions.hex_4e.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInjGeoPf
import Definitions.hex_6a.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSheafCut
import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
import Definitions.hex_b6.hex_69.Def_Development_EtaleCohomology_CohomologicalPurity_FixLeafIndExc
import Definitions.hex_c6.hex_ab.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafIndExc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafIndExc

theorem LateralTheory.Fin.LeafIndExc.etale_boundary_monomorphism_of_thom_isomorphism : LateralTheory.CohomologicalPurity.Bd.LeafMono := by sorry
