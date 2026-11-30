-- Prove2me | Theorems.hex_d1.hex_52.Thm_Formalism_IndefR_Fock_Alg_cart_of
-- name    : Formalism.IndefR.Fock.Alg.cart_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:19:03.707418+00:00
-- url     : https://prove2.me/theorems/d1524692-a694-5e7e-8baa-05305b2a859f
-- title:
--   Alg: cart of
-- statement:
--   The Alg construction uses the cart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L357-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L357-L374

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk

theorem Formalism.IndefR.Fock.Alg.cart_of {k : ℕ} {B Bi D s G : Matrix (Fin k) (Fin k) ℂ} (h1 : Bi * B = 1) (h2 : B * Bi = 1)
    (hD : D * D = 1) (hDh : Dᴴ = D) (hs : s = B * D * Bi) (hG : G = Biᴴ * D * Bi) :
    s * s = 1 ∧ sᴴ * G * s = G ∧ sᴴ * G = G * s ∧ (B * D * Bᴴ) * sᴴ = s * (B * D * Bᴴ) ∧ G * (B * D * Bᴴ) = 1 := by sorry
