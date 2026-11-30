-- Prove2me | Theorems.hex_ad.hex_67.Thm_UpperTheory_Cb_etale_excision_hocolim_of_local_properties
-- name    : UpperTheory.Cb.etale_excision_hocolim_of_local_properties
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:05.461296+00:00
-- url     : https://prove2.me/theorems/ad67d358-b0df-5c94-993e-3935460f0e10
-- title:
--   Cb: etale excision hocolim of local properties
-- statement:
--   The Cb construction uses the etale excision hocolim of local properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleExcisionHocolimOfLocalProperties.lean#L141-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleExcisionHocolimOfLocalProperties.lean#L141-L155

import Mathlib
import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_ba.hex_53.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleExcisionHocolimOfLocalProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb

theorem UpperTheory.Cb.etale_excision_hocolim_of_local_properties :
    LateralTheory.CohomologicalPurity.TubeCut.LeafExcLevel → LateralTheory.CohomologicalPurity.TubeCut.LeafLevel → LateralTheory.CohomologicalPurity.TubeCut.LeafHsSum → LateralTheory.CohomologicalPurity.LeafAW → LateralTheory.CohomologicalPurity.LeafBd → LateralTheory.CohomologicalPurity.LeafExc → LateralTheory.CohomologicalPurity.LeafHens → LateralTheory.CohomologicalPurity.LeafIndExc → LateralTheory.CohomologicalPurity.TubeCut.LeafExcHoc := by sorry
