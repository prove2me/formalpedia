-- Prove2me | Theorems.hex_b5.hex_04.Thm_GlobalTheory_CompanionTheory_WaveSpd_om_section
-- name    : GlobalTheory.CompanionTheory.WaveSpd.om_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:30:55.776594+00:00
-- url     : https://prove2.me/theorems/b504be48-2e07-5531-a89c-0f3a787ea30b
-- title:
--   Wave Spd: om section
-- statement:
--   The Wave Spd construction uses the om section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirRightLaplacianFormula.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirRightLaplacianFormula.lean#L42-L52

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_25.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FderivZeroApply
import Definitions.hex_42.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdSkewEqConst
import Definitions.hex_40.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd

theorem GlobalTheory.CompanionTheory.WaveSpd.om_section {n : ℕ} (E : KMod n) : ∃ A : E.V →L[ℂ] E.V, ∀ f ∈ CE E, ∀ g ∈ GLs n,
    Om f g = (1 / 4 : ℂ) • ∑ p : Ix n, Rd (hm p) (Rd (hm p) f) g + A (f g) := by sorry
