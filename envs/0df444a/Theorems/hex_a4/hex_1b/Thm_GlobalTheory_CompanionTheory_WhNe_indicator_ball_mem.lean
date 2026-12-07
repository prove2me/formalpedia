-- Prove2me | Theorems.hex_a4.hex_1b.Thm_GlobalTheory_CompanionTheory_WhNe_indicator_ball_mem
-- name    : GlobalTheory.CompanionTheory.WhNe.indicator_ball_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:29.488651+00:00
-- url     : https://prove2.me/theorems/a41bf7cc-6a72-5023-a515-a09e904d8a54
-- title:
--   Wh Ne: indicator ball mem
-- statement:
--   The Wh Ne construction uses the indicator ball mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L60-L62

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WhNe.indicator_ball_mem :
    (valBall F 0 : Set F).indicator (fun _ => (1 : ℂ)) ∈ schwartzBruhat F := by sorry
