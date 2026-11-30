-- Prove2me | Theorems.hex_95.hex_b5.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_Pl_res_frob_pow
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.Pl.res_frob_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:36:22.199452+00:00
-- url     : https://prove2.me/theorems/95b5c5f9-3f16-44ee-8bab-692bbf60615d
-- title:
--   Pl: res frob pow
-- statement:
--   The Pl construction uses the res frob pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/NatCastMulTmul.lean#L156-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/NatCastMulTmul.lean#L156-L161

import Definitions.hex_ff.hex_bd.Def_Formalism_LocalToGlobal_CharacterGerms_CompleteOfBasis
import Definitions.hex_39.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_DetNeZeroOfChars
import Definitions.hex_2e.hex_3a.Def_Formalism_LocalToGlobal_CharacterGerms_NatCastMulTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct IsLocalRing
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.UpFBr Formalism.L2.FormalSeriesBounds.UpFBr.Pl
variable {l : ℕ} [Fact l.Prime] {OE : Type} [CommRing OE]
variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℤ_[l] R]
variable {d : ℕ} [NeZero d] (em : ZMod d → OE →+* R)

theorem Formalism.L2.FormalSeriesBounds.UpFBr.Pl.res_frob_pow (hfrob : ∀ a x, em (a + 1) x - em a x ^ l ∈ maximalIdeal R) (a : ZMod d) (x : OE) :
    ∀ k : ℕ, residue R (em (a + (k : ZMod d)) x) = residue R (em a x) ^ (l ^ k)
  := by sorry
