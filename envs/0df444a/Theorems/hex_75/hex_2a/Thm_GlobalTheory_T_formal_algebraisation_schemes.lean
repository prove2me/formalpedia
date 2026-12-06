-- Prove2me | Theorems.hex_75.hex_2a.Thm_GlobalTheory_T_formal_algebraisation_schemes
-- name    : GlobalTheory.T.formal_algebraisation_schemes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:30:56.016367+00:00
-- url     : https://prove2.me/theorems/752a9121-09a8-513e-b3df-6f16f8b292ad
-- title:
--   T: formal algebraisation schemes
-- statement:
--   The T construction uses the formal algebraisation schemes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalAlgebraisationSchemesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalAlgebraisationSchemesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f8.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalAlgebraisationSchemes
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_df.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalAlgebraisationSchemesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formal_algebraisation_schemes : GEClosedProj → GlobalTheory.Published.FormalAlgebraisation.Schemes := by sorry
