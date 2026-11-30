-- Prove2me | Theorems.hex_60.hex_9d.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_rhsO
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.map_rhsO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:32.182349+00:00
-- url     : https://prove2.me/theorems/609d6c39-10e4-55d3-98c3-d3b50241a878
-- title:
--   Bidet Pairing: map rhs O
-- statement:
--   The Bidet Pairing construction uses the map rhs O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L447-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L447-L454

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

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.map_rhsO {n : ℕ} (μ : Fin n → ℕ) (c : ℕ) (x : Fin n → ℕ → A)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) :
    f (rhsO A n μ c x I) = rhsO B n μ c (fun a i => f (x a i)) I := by sorry
