-- Prove2me | Theorems.hex_73.hex_71.Thm_GlobalTheory_CompanionTheory_GLK_Pair_brk_four
-- name    : GlobalTheory.CompanionTheory.GLK.Pair.brk_four
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:17:52.664102+00:00
-- url     : https://prove2.me/theorems/73712500-ab74-521c-b01d-b597ccea4292
-- title:
--   Pair: brk four
-- statement:
--   The Pair construction uses the brk four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean#L92-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean#L92-L108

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

theorem GlobalTheory.CompanionTheory.GLK.Pair.brk_four (hs : ∀ (r : ℝ) X, D ((r : ℂ) • X) = (r : ℂ) • D X)
    (hb : ∀ X Y, D (X * Y - Y * X) = D X * D Y - D Y * D X) (Z W : Mat n) :
    D Z * D W - D W * D Z = D (Z * W - W * Z) ∧
    D (Complex.I • Z) * D W - D W * D (Complex.I • Z) = D (Complex.I • (Z * W - W * Z)) ∧
    D Z * D (Complex.I • W) - D (Complex.I • W) * D Z = D (Complex.I • (Z * W - W * Z)) ∧
    D (Complex.I • Z) * D (Complex.I • W) - D (Complex.I • W) * D (Complex.I • Z) = -D (Z * W - W * Z) := by sorry
