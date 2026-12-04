-- Prove2me | Theorems.hex_c7.hex_22.Thm_GlobalTheory_CompanionTheory_GLK_Pair_eP_units
-- name    : GlobalTheory.CompanionTheory.GLK.Pair.eP_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:17:42.430787+00:00
-- url     : https://prove2.me/theorems/c722b07b-318f-5170-a722-e35b68e1cb62
-- title:
--   Pair: e P units
-- statement:
--   The Pair construction uses the e P units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean#L139-L145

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

theorem GlobalTheory.CompanionTheory.GLK.Pair.eP_units (ha : ∀ X Y, D (X + Y) = D X + D Y) (hs : ∀ (r : ℝ) X, D ((r : ℂ) • X) = (r : ℂ) • D X)
    (hb : ∀ X Y, D (X * Y - Y * X) = D X * D Y - D Y * D X) (a b c d : Fin n) :
    e1 D a b * e1 D c d - e1 D c d * e1 D a b =
      (if b = c then e1 D a d else 0) - (if d = a then e1 D c b else 0) := by sorry
