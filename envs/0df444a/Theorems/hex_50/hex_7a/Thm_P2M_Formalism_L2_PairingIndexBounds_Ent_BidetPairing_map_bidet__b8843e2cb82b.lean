-- Prove2me | Theorems.hex_50.hex_7a.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_bidet__b8843e2cb82b
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_bidet__b8843e2cb82b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:00.121349+00:00
-- url     : https://prove2.me/theorems/507a95e6-d43f-54b8-80ed-c502da2eaea6
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map bidet  b8843e2cb82b: P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map bidet  b8843e2cb82b
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map bidet  b8843e2cb82b construction uses the P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map bidet  b8843e2cb82b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L415-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L415-L423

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

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_bidet__b8843e2cb82b {n c : ℕ} (sz : Fin c → ℕ) (hsz : ∀ k, sz k ≤ n) (I : ∀ k, Fin (sz k) → Fin n) :
    map f (bideterminant A sz hsz I) = bideterminant B sz hsz I := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«BidetPairing».«map_bidet'» := P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_bidet__b8843e2cb82b
