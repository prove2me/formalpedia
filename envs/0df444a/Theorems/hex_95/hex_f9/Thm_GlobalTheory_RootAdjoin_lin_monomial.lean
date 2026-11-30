-- Prove2me | Theorems.hex_95.hex_f9.Thm_GlobalTheory_RootAdjoin_lin_monomial
-- name    : GlobalTheory.RootAdjoin.lin_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:03.628391+00:00
-- url     : https://prove2.me/theorems/95f91bbe-7f19-44d1-b1a0-a269c199235f
-- title:
--   Root Adjoin: lin monomial
-- statement:
--   The Root Adjoin construction uses the lin monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L53-L56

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

theorem GlobalTheory.RootAdjoin.lin_monomial (a : Fin r →₀ ℕ) (c : R) : lin n x (monomial a c) = c * wt n x a := by sorry
