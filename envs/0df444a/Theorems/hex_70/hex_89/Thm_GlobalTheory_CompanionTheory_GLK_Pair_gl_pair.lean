-- Prove2me | Theorems.hex_70.hex_89.Thm_GlobalTheory_CompanionTheory_GLK_Pair_gl_pair
-- name    : GlobalTheory.CompanionTheory.GLK.Pair.gl_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:17:33.192382+00:00
-- url     : https://prove2.me/theorems/7089a6ff-7ed3-59c9-912e-7463ddf5bbd8
-- title:
--   Pair: gl pair
-- statement:
--   The Pair construction uses the gl pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean#L157-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean#L157-L169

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

theorem GlobalTheory.CompanionTheory.GLK.Pair.gl_pair : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (D : Mat n → Module.End ℂ V),
    (∀ X Y, D (X + Y) = D X + D Y) → (∀ (r : ℝ) X, D ((r : ℂ) • X) = (r : ℂ) • D X) →
    (∀ X Y, D (X * Y - Y * X) = D X * D Y - D Y * D X) →
    Formalism.REAL.GlRel (e1 D) ∧ Formalism.REAL.GlRel (e2 D) ∧ ∀ a b c d, e1 D a b * e2 D c d = e2 D c d * e1 D a b := by sorry
