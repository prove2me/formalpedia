-- Prove2me | Theorems.hex_a0.hex_db.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_prod_kap
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.prod_kap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:37.723822+00:00
-- url     : https://prove2.me/theorems/a0db4fb5-b2bf-5079-b070-53d445e1ba43
-- title:
--   Bidet Pairing: prod kap
-- statement:
--   The Bidet Pairing construction uses the prod kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L214-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L214-L219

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
variable {n : ℕ} {μ : Fin n → ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.prod_kap {M : Type*} [CommMonoid M] (hμ : Antitone μ) (c : ℕ) (hc : ∀ t, μ t ≤ c) (F : ℕ → M)
    (hF : F 0 = 1) :
    ∏ k : Fin c, F (n - colH μ k.val) =
      ∏ s : Fin n, F (s.val + 1) ^ ((fun t : Fin n => c - μ t.rev) s - nuNext (fun t : Fin n => c - μ t.rev) s) := by sorry
