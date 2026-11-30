-- Prove2me | Theorems.hex_b1.hex_ac.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_iSup_wtDual_eq_top
-- name    : GlobalTheory.CompanionTheory.RealCount.Tope.iSup_wtDual_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:15.476643+00:00
-- url     : https://prove2.me/theorems/b1acd347-b362-5c24-872c-d1a6eee1a115
-- title:
--   Tope: i Sup wt Dual eq top
-- statement:
--   The Tope construction uses the i Sup wt Dual eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightSpacesSpan.lean#L183-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightSpacesSpan.lean#L183-L209

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_5f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightSpacesSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
open PositivityTheory.RgBcC Module.End GlobalTheory.CompanionTheory.RealCount.TorusSpan

theorem GlobalTheory.CompanionTheory.RealCount.Tope.iSup_wtDual_eq_top {n : ℕ} (E : KMod n) : (⨆ μ, wtDual E μ) = ⊤ := by sorry
