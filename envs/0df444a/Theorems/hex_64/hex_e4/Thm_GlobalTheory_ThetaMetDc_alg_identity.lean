-- Prove2me | Theorems.hex_64.hex_e4.Thm_GlobalTheory_ThetaMetDc_alg_identity
-- name    : GlobalTheory.ThetaMetDc.alg_identity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:10.203772+00:00
-- url     : https://prove2.me/theorems/64e484de-2f68-5c34-aa29-8249a44ff0ee
-- title:
--   Theta Met Dc: alg identity
-- statement:
--   The Theta Met Dc construction uses the alg identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormFderivComplex.lean#L10-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormFderivComplex.lean#L10-L52

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
import Definitions.hex_19.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormFderivComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetDc

theorem GlobalTheory.ThetaMetDc.alg_identity {g : ℕ} (p y a b r dq : Fin g → ℝ) (Y X x' : Fin g → Fin g → ℝ)
    (hY : ∀ i j, Y i j = Y j i) (hX : ∀ i j, X i j = X j i)
    (hy : ∀ k, y k = ∑ j, p j * Y j k)
    (hd : ∀ k, ∑ j, (p j * x' j k + Y j k * a j) = r k)
    (hc : ∀ k, r k = ∑ j, (p j * x' j k + X j k * b j) + dq k) :
    ∑ i, (p i * r i + y i * a i) =
      ∑ i, (p i * ∑ k, (X i k * b k + p k * x' i k) + (∑ k, X i k * p k) * b i) +
        2 * ∑ i, p i * dq i := by sorry
