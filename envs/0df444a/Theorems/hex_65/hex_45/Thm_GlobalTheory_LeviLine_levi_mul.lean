-- Prove2me | Theorems.hex_65.hex_45.Thm_GlobalTheory_LeviLine_levi_mul
-- name    : GlobalTheory.LeviLine.levi_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:39:38.080826+00:00
-- url     : https://prove2.me/theorems/6545b551-92cc-52a5-b422-80152ba9e76f
-- title:
--   Levi Line: levi mul
-- statement:
--   The Levi Line construction uses the levi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneLocalFactor.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneLocalFactor.lean#L92-L101

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviLine
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
variable {c J}

theorem GlobalTheory.LeviLine.levi_mul (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = -J i j) {x y : Fin n → R}
    (hxx : sf c J x x = 0) (hyy : sf c J y y = 0) (hxy : sf c J x y = 1) (t s t' s' : R) :
    levi c J x y t s * levi c J x y t' s' = levi c J x y (t * t') (s * s') := by sorry
