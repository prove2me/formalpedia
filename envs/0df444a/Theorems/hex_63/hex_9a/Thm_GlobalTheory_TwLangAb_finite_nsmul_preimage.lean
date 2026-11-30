-- Prove2me | Theorems.hex_63.hex_9a.Thm_GlobalTheory_TwLangAb_finite_nsmul_preimage
-- name    : GlobalTheory.TwLangAb.finite_nsmul_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:49.840906+00:00
-- url     : https://prove2.me/theorems/639a66ca-7b3f-4139-b0d7-b9b320dd7a9d
-- title:
--   Tw Lang Ab: finite nsmul preimage
-- statement:
--   The Tw Lang Ab construction uses the finite nsmul preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFixedCosetDecomposition.lean#L10-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFixedCosetDecomposition.lean#L10-L36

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

theorem GlobalTheory.TwLangAb.finite_nsmul_preimage {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (r : ℕ) (hr : 0 < r)
    (T : Set A) (hT : T.Finite) : {a : A | r • a ∈ T}.Finite := by sorry
