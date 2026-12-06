-- Prove2me | Theorems.hex_56.hex_09.Thm_GlobalTheory_CompanionTheory_StrongMultOne_spherical_almost_everywhere_of_bounded
-- name    : GlobalTheory.CompanionTheory.StrongMultOne.spherical_almost_everywhere_of_bounded
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:54:47.176136+00:00
-- url     : https://prove2.me/theorems/5609b3ab-ee3d-5ffe-be93-6f23e507d4a3
-- title:
--   Strong Mult One: spherical almost everywhere of bounded
-- statement:
--   The Strong Mult One construction uses the spherical almost everywhere of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalAlmostEverywhereOfBounded.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalAlmostEverywhereOfBounded.lean#L11-L46

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_4c.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalAlmostEverywhereOfBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter GlobalTheory.CuspRep GlobalTheory.LFun Formalism.L2.Host PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StrongMultOne

theorem GlobalTheory.CompanionTheory.StrongMultOne.spherical_almost_everywhere_of_bounded : G1 → AlmostEverywhereSpherical := by sorry
