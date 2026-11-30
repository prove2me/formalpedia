-- Prove2me | Theorems.hex_79.hex_79.Thm_GlobalTheory_CompanionTheory_TraceJac_exists_good_poly
-- name    : GlobalTheory.CompanionTheory.TraceJac.exists_good_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:16:50.250706+00:00
-- url     : https://prove2.me/theorems/7979ed09-91dd-4bf9-9c74-ce7e32c5d4f1
-- title:
--   Trace Jac: exists good poly
-- statement:
--   The Trace Jac construction uses the exists good poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGoodPoly.lean#L34-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGoodPoly.lean#L34-L70

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
open Polynomial

theorem GlobalTheory.CompanionTheory.TraceJac.exists_good_poly {R S : Type*} [CommRing R] [CommRing S] [Nontrivial R] [Algebra R S]
    [Algebra.IsIntegral R S] (hnat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) (P : Ideal S) (hP : P ≠ ⊤)
    (b : S) : ∃ G : R[X], aeval b G ∈ P ∧ aeval b (derivative G) ∉ P := by sorry
