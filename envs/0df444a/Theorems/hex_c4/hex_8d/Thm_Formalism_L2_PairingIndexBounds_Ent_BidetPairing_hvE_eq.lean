-- Prove2me | Theorems.hex_c4.hex_8d.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_hvE_eq
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.hvE_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:27:04.219054+00:00
-- url     : https://prove2.me/theorems/c48d35c6-b7d3-49ce-85e3-1c9907c568a0
-- title:
--   Bidet Pairing: hv E eq
-- statement:
--   The Bidet Pairing construction uses the hv E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L165-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L165-L181

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_le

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

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.hvE_eq (K : Type) [CommRing K] (n : ℕ) (ν : Fin n → ℕ) (hν : Antitone ν) (c : ℕ) (hc : ∀ t, ν t ≤ c)
    (x : Fin n → ℕ → K) :
    hvE (fun a i => C (x a i)) (yV K n) c (fun k => colH ν k.val) (fun k => colH_le ν k.val) =
      rowAct K (Matrix.of fun i a : Fin n => x a i.val) (hw K le_rfl ν) := by sorry
