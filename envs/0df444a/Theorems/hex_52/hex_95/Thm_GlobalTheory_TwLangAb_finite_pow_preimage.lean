-- Prove2me | Theorems.hex_52.hex_95.Thm_GlobalTheory_TwLangAb_finite_pow_preimage
-- name    : GlobalTheory.TwLangAb.finite_pow_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:52.376628+00:00
-- url     : https://prove2.me/theorems/529583a8-00f9-5b4e-b013-1e2f0c5aaff6
-- title:
--   Tw Lang Ab: finite pow preimage
-- statement:
--   The Tw Lang Ab construction uses the finite pow preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFixedCosetDecomposition.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFixedCosetDecomposition.lean#L38-L46

import Mathlib
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwLangAb

theorem GlobalTheory.TwLangAb.finite_pow_preimage {Q : Type*} [CommGroup Q] [Group.FG Q] (r : ℕ) (hr : 0 < r)
    (T : Set Q) (hT : T.Finite) : {x : Q | x ^ r ∈ T}.Finite := by sorry
