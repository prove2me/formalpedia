-- Prove2me | Theorems.hex_c4.hex_28.Thm_PositivityTheory_Rg_Cz_clozelCohomological_of_rest
-- name    : PositivityTheory.Rg.Cz.clozelCohomological_of_rest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:37:21.482829+00:00
-- url     : https://prove2.me/theorems/c4285722-2350-514b-9d69-ba64bd253d51
-- title:
--   Cz: clozel Cohomological of rest
-- statement:
--   The Cz construction uses the clozel Cohomological of rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ClozelCohomologicalOfRest.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ClozelCohomologicalOfRest.lean#L17-L21

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_85.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_GelfandValueOne_CasVal
import Definitions.hex_22.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_TensForm
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_CoordConjAtEmb
import Definitions.hex_a0.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_EmbeddingConjugation_CoordConjEmbedding
import Definitions.hex_5d.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds
import Definitions.hex_db.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_UnitaryTwistCoordinates_UnitTw
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
import Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinMapEq
import Definitions.hex_da.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapSingleAtEmb
import Definitions.hex_6e.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Harmonic
import Definitions.hex_ee.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ClozelCohomologicalOfRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz

theorem PositivityTheory.Rg.Cz.clozelCohomological_of_rest (h1 : KType) (hgk : GKData) (hw : WhitLie) (hka : KugaAbs) (hkg : KugaGlue)
    (hcg : CoefGlue) (hco : Cochain) (hcb : CasBound) : GlobalTheory.Published.ClozelCohomological := by sorry
