-- Prove2me | Theorems.hex_5c.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Ent_ConjugatePartitionShape_card_ge_eq
-- name    : Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape.card_ge_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:10.705248+00:00
-- url     : https://prove2.me/theorems/5cf52100-0c10-48c3-a473-1d91c9beed49
-- title:
--   Conjugate Partition Shape: card ge eq
-- statement:
--   The Conjugate Partition Shape construction uses the card ge eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ShapeEvenHolds.lean#L94-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ShapeEvenHolds.lean#L94-L115

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Mathlib
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS
open Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape

theorem Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape.card_ge_eq {n K K' : ℕ} (sz : Fin K → ℕ) (sz' : Fin K' → ℕ) (hsz : ∀ k, sz k ≤ n) (hsz' : ∀ k, sz' k ≤ n)
    (h : (shapeDeg sz : Fin n → ℕ) = shapeDeg sz') (l : ℕ) (hl : 0 < l) :
    (Finset.univ.filter fun k => l ≤ sz k).card = (Finset.univ.filter fun k => l ≤ sz' k).card := by sorry
