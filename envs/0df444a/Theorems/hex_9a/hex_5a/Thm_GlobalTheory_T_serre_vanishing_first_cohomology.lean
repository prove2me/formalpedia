-- Prove2me | Theorems.hex_9a.hex_5a.Thm_GlobalTheory_T_serre_vanishing_first_cohomology
-- name    : GlobalTheory.T.serre_vanishing_first_cohomology
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:11:40.606684+00:00
-- url     : https://prove2.me/theorems/9a5ac5f5-4c0b-5b80-bd6f-4682ea162611
-- title:
--   T: serre vanishing first cohomology
-- statement:
--   The T construction uses the serre vanishing first cohomology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreVanishingFirstCohomologyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreVanishingFirstCohomologyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_50.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreVanishingFirstCohomology
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_aa.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreVanishingFirstCohomologyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.serre_vanishing_first_cohomology : ∀ (A : Type) [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ {F : X.Modules}, IsCoherent F → ∃ n₂ : ℤ, ∀ n, n₂ ≤ n → Subsingleton (GlobalTheory.coh (GlobalTheory.twistZ F H n) 1) := by sorry
