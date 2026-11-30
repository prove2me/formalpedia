-- Prove2me | Theorems.hex_60.hex_f8.Thm_GlobalTheory_RootAdjoin_wt_zero
-- name    : GlobalTheory.RootAdjoin.wt_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:02:02.584931+00:00
-- url     : https://prove2.me/theorems/60f8a317-2e83-5fba-8eac-da1d77975034
-- title:
--   Root Adjoin: wt zero
-- statement:
--   The Root Adjoin construction uses the wt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L48-L48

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

theorem GlobalTheory.RootAdjoin.wt_zero : wt n x 0 = 1 := by sorry
