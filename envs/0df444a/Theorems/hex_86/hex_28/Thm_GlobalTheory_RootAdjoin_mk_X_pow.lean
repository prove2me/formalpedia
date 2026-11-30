-- Prove2me | Theorems.hex_86.hex_28.Thm_GlobalTheory_RootAdjoin_mk_X_pow
-- name    : GlobalTheory.RootAdjoin.mk_X_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:02:08.249105+00:00
-- url     : https://prove2.me/theorems/8628bac6-f3e7-4399-b713-4baa3f26ace6
-- title:
--   Root Adjoin: mk X pow
-- statement:
--   The Root Adjoin construction uses the mk X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L83-L86

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open MvPolynomial
open GlobalTheory GlobalTheory.RootAdjoin
variable {R : Type} [CommRing R] {r : ℕ} (n : ℕ) (x : Fin r → R)

theorem GlobalTheory.RootAdjoin.mk_X_pow (j : Fin r) :
    Ideal.Quotient.mk (rel n x) (X j) ^ n = Ideal.Quotient.mk (rel n x) (C (x j)) := by sorry
