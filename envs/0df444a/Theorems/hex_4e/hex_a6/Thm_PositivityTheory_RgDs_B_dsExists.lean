-- Prove2me | Theorems.hex_4e.hex_a6.Thm_PositivityTheory_RgDs_B_dsExists
-- name    : PositivityTheory.RgDs.B.dsExists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:22:47.833086+00:00
-- url     : https://prove2.me/theorems/4ea686e7-239c-5db7-b969-0e0362e9d077
-- title:
--   B: ds Exists
-- statement:
--   The B construction uses the ds Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesCoverExists.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesCoverExists.lean#L16-L16

import Definitions.hex_20.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_CoverExistsOf
import Definitions.hex_06.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_ExplicitFunctionSquareIntegrable
import Definitions.hex_8d.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_KeyIdentityHolds
import Definitions.hex_b8.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_HilbertSpaceRealisationHolds
import Definitions.hex_f3.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementsActByGelfandValues
import Definitions.hex_b1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitActGlRel
import Definitions.hex_bd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapQdetEtr
import Definitions.hex_4a.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EwordCoef
import Definitions.hex_ed.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumCycWordEqEtr
import Definitions.hex_3e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFinSmoothBoth
import Definitions.hex_3e.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsDSSkImpUpqRep
import Definitions.hex_26.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefSmoothOnG
import Definitions.hex_93.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesCoverExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgDs PositivityTheory.RgDs.B

theorem PositivityTheory.RgDs.B.dsExists : GlobalTheory.Dec.DSExists := by sorry
