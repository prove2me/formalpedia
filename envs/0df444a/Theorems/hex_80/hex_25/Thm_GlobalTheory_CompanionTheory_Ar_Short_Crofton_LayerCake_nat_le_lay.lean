-- Prove2me | Theorems.hex_80.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_nat_le_lay
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.nat_le_lay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:17:00.059488+00:00
-- url     : https://prove2.me/theorems/80250985-ecc8-5a37-b833-7b3d61977dae
-- title:
--   Layer Cake: nat le lay
-- statement:
--   The Layer Cake construction uses the nat le lay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L30-L39

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.nat_le_lay {x : ℝ≥0∞} {N : ℕ} (h : (N : ℝ≥0∞) < x) : (N : ℝ≥0∞) ≤ lay x := by sorry
