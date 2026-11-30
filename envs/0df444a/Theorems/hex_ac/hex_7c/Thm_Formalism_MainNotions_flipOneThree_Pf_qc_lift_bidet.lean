-- Prove2me | Theorems.hex_ac.hex_7c.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_lift_bidet
-- name    : Formalism.MainNotions.flipOneThree.Pf.qc_lift_bidet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:01:38.421237+00:00
-- url     : https://prove2.me/theorems/ac7c51b5-a5f7-5e61-8c3c-16f0eb08cba0
-- title:
--   Pf: qc lift bidet
-- statement:
--   The Pf construction uses the qc lift bidet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L201-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L201-L251

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.qc_lift_bidet (A : Type) [CommRing A] (r : ℕ) : ∀ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ r)
    (I : ∀ k, Fin (sz k) → Fin r),
    ∃ (d : ℕ) (s : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A),
      (∀ t : Fin r, t.val = 0 → shapeDeg sz t = d) ∧ (r = 0 → d = 0) ∧
      s ∈ dualWeyl A (r + 1 + 1) (r + 1 + 1) (shapeC d (shapeDeg sz)) ∧ RowA 0 s d ∧ RowA (Fin.last (r + 1)) s 0 ∧
      resY A r s = bideterminant A sz hsz I := by sorry
