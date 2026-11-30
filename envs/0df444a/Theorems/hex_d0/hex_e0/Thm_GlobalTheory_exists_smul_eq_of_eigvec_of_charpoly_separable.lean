-- Prove2me | Theorems.hex_d0.hex_e0.Thm_GlobalTheory_exists_smul_eq_of_eigvec_of_charpoly_separable
-- name    : GlobalTheory.exists_smul_eq_of_eigvec_of_charpoly_separable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:22.842824+00:00
-- url     : https://prove2.me/theorems/d0e05e3d-58c6-5325-8baf-9da9ebf7a8ad
-- title:
--   Global Theory: exists smul eq of eigvec of charpoly separable
-- statement:
--   The Global Theory construction uses the exists smul eq of eigvec of charpoly separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveEigenvectorOfSimilitudeUnique.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveEigenvectorOfSimilitudeUnique.lean#L9-L24

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_6e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveEigenvectorOfSimilitudeUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory

theorem GlobalTheory.exists_smul_eq_of_eigvec_of_charpoly_separable {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g.charpoly.Separable) {μ : ℂ} {x y : Fin n → ℂ} (hx0 : x ≠ 0)
    (hx : g *ᵥ x = μ • x) (hy : g *ᵥ y = μ • y) : ∃ c : ℂ, y = c • x := by sorry
