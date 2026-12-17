-- Prove2me | Theorems.hex_a5.hex_43.Thm_GlobalTheory_T_spherical_bound_of_heights
-- name    : GlobalTheory.T.spherical_bound_of_heights
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:37:13.405483+00:00
-- url     : https://prove2.me/theorems/a543a212-f848-5475-9ed9-1ea1ea3a887f
-- title:
--   T: spherical bound of heights
-- statement:
--   The T construction uses the spherical bound of heights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalBoundOfHeightsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalBoundOfHeightsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundOfHeights
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ea.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundOfHeightsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.spherical_bound_of_heights : HtExist → SphBound := by sorry
