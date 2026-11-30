-- Prove2me | Theorems.hex_79.hex_97.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_sum2
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.sum2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:48:21.414273+00:00
-- url     : https://prove2.me/theorems/79978417-5b9a-5192-afad-9f1eda875a94
-- title:
--   SX: sum2
-- statement:
--   The SX construction uses the sum2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2326-L2335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2326-L2335

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.NFx4.SX.sum2 {X : Type*} [AddCommMonoid X] (s : Finset ℕ) (F : ℕ → ℕ → X) {j l : ℕ} (hj : j ∈ s) (hl : l ∈ s)
    (hjl : j ≠ l) (h0 : ∀ m ∈ s, ∀ i ∈ s, ¬ ((i = j ∧ m = l) ∨ (i = l ∧ m = j)) → F i m = 0) :
    ∑ m ∈ s, ∑ i ∈ s, F i m = F j l + F l j := by sorry
