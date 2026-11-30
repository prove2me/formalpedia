-- Prove2me | Theorems.hex_89.hex_ee.Thm_P2M_LateralTheory_CohomologicalPurity_HK_pull_id__402aab1a4df7
-- name    : P2M_LateralTheory_CohomologicalPurity_HK_pull_id__402aab1a4df7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:33:17.308135+00:00
-- url     : https://prove2.me/theorems/89ee491b-5b89-535c-853d-7dbee3709546
-- title:
--   P2 M Lateral Theory Cohomological Purity HK pull id  402aab1a4df7: P2 M Lateral Theory Cohomological Purity HK pull id  402aab1a4df7
-- statement:
--   The P2 M Lateral Theory Cohomological Purity HK pull id  402aab1a4df7 construction uses the P2 M Lateral Theory Cohomological Purity HK pull id  402aab1a4df7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean#L25-L31

import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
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

theorem P2M_LateralTheory_CohomologicalPurity_HK_pull_id__402aab1a4df7 (R : Type) [CommRing R] (K : Cx R) (F : Shv R) (n : ℤ) (x : HK R K F n) :
    HK.pull R (𝟙 K) F n x = x := by sorry

alias «LateralTheory».«CohomologicalPurity».«HK».«pull_id'» := P2M_LateralTheory_CohomologicalPurity_HK_pull_id__402aab1a4df7
