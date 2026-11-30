-- Prove2me | Theorems.hex_b2.hex_d5.Thm_UpperTheory_V_Bern_genB_mem
-- name    : UpperTheory.V.Bern.genB_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:41:36.053139+00:00
-- url     : https://prove2.me/theorems/b2d5f8d2-e9d1-4e90-82cd-cc9606d2eaa9
-- title:
--   Bern: gen B mem
-- statement:
--   The Bern construction uses the gen B mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/BernoulliNumbers/MapGenBChar.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/BernoulliNumbers/MapGenBChar.lean#L45-L48

import Mathlib
import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.Bern

theorem UpperTheory.V.Bern.genB_mem {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} (k : ℕ) (Φ : ZMod N → R) (A : Subalgebra ℚ R)
    (h : ∀ a, Φ a ∈ A) : genB k Φ ∈ A := by sorry
