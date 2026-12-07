-- Prove2me | Theorems.hex_4a.hex_bc.Thm_GlobalTheory_CompanionTheory_StdCharQ_differentExp_rat
-- name    : GlobalTheory.CompanionTheory.StdCharQ.differentExp_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:04.501453+00:00
-- url     : https://prove2.me/theorems/4abc8742-80f1-53b1-ae76-058c12853e6a
-- title:
--   Std Char Q: different Exp rat
-- statement:
--   The Std Char Q construction uses the different Exp rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentIdealRat.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentIdealRat.lean#L13-L14

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdCharQ

theorem GlobalTheory.CompanionTheory.StdCharQ.differentExp_rat (v : HeightOneSpectrum (𝓞 ℚ)) : differentExp v = 0 := by sorry
