-- Prove2me | Theorems.hex_6f.hex_85.Thm_GlobalTheory_CompanionTheory_GLK_Pair_fP_zero
-- name    : GlobalTheory.CompanionTheory.GLK.Pair.fP_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:17:06.910049+00:00
-- url     : https://prove2.me/theorems/6f85e376-54d2-5112-998a-f559e210ebd7
-- title:
--   Pair: f P zero
-- statement:
--   The Pair construction uses the f P zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean#L79-L80

import Mathlib
import Definitions.hex_c8.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JBConjTranspose
import Definitions.hex_e5.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieGeneratorsGlRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.LinRed GlobalTheory.CompanionTheory.GLK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat G th IsThetaOp)
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLK GlobalTheory.CompanionTheory.GLK.Pair
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {D : Mat n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.GLK.Pair.fP_zero (hs : ∀ (r : ℝ) X, D ((r : ℂ) • X) = (r : ℂ) • D X) : fP D (0 : Mat n) = 0 := by sorry
