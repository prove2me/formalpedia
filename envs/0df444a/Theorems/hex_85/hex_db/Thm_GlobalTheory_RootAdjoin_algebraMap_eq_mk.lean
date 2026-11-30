-- Prove2me | Theorems.hex_85.hex_db.Thm_GlobalTheory_RootAdjoin_algebraMap_eq_mk
-- name    : GlobalTheory.RootAdjoin.algebraMap_eq_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:08.718227+00:00
-- url     : https://prove2.me/theorems/85dbad26-13ee-498a-9352-ce9219f4ec27
-- title:
--   Root Adjoin: algebra Map eq mk
-- statement:
--   The Root Adjoin construction uses the algebra Map eq mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L72-L73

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

theorem GlobalTheory.RootAdjoin.algebraMap_eq_mk (z : R) :
    algebraMap R (MvPolynomial (Fin r) R ⧸ rel n x) z = Ideal.Quotient.mk (rel n x) (C z) := by sorry
