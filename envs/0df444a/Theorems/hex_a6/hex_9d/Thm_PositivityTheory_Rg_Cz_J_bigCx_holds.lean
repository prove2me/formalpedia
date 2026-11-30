-- Prove2me | Theorems.hex_a6.hex_9d.Thm_PositivityTheory_Rg_Cz_J_bigCx_holds
-- name    : PositivityTheory.Rg.Cz.J.bigCx_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:29:51.368308+00:00
-- url     : https://prove2.me/theorems/a69de02f-3288-5e0f-865d-9de75f1e6c60
-- title:
--   J: big Cx holds
-- statement:
--   The J construction uses the big Cx holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/CoordConjAtEmb.lean#L64-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/CoordConjAtEmb.lean#L64-L155

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_CoordConjAtEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J

theorem PositivityTheory.Rg.Cz.J.bigCx_holds : BigCx := by sorry
