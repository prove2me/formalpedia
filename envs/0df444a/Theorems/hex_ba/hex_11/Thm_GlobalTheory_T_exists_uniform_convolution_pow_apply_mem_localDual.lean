-- Prove2me | Theorems.hex_ba.hex_11.Thm_GlobalTheory_T_exists_uniform_convolution_pow_apply_mem_localDual
-- name    : GlobalTheory.T.exists_uniform_convolution_pow_apply_mem_localDual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:11.471486+00:00
-- url     : https://prove2.me/theorems/ba116902-0492-51da-8b41-c8ce4cf21436
-- title:
--   T: exists uniform convolution pow apply mem local Dual
-- statement:
--   The T construction uses the exists uniform convolution pow apply mem local Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformConvolutionPowApplyMemLocalDualStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformConvolutionPowApplyMemLocalDualStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ee.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformConvolutionPowApplyMemLocalDual
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_15.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformConvolutionPowApplyMemLocalDualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_uniform_convolution_pow_apply_mem_localDual : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (n : ℕ) (m : Ideal O), m.IsMaximal → IsLocalRing (G.dual.A n) → ∃ r : ℕ, ∀ φ : G.dual.A n, φ 1 ∈ m → ∀ s, r ≤ s → ∀ a : G.A n, (φ ^ s) a ∈ m := by sorry
