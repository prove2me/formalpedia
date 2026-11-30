-- Prove2me | Theorems.hex_50.hex_b9.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_lhsO
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.map_lhsO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:30.242857+00:00
-- url     : https://prove2.me/theorems/50b92553-0935-5f4e-bb57-22d89790cc45
-- title:
--   Bidet Pairing: map lhs O
-- statement:
--   The Bidet Pairing construction uses the map lhs O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L441-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L441-L445

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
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
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.map_lhsO {n : ℕ} (μ : Fin n → ℕ) (c : ℕ) (x : Fin n → ℕ → A)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) :
    f (lhsO A n μ c x I) = lhsO B n μ c (fun a i => f (x a i)) I := by sorry
