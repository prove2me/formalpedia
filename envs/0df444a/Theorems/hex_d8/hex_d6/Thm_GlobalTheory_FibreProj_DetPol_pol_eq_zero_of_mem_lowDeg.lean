-- Prove2me | Theorems.hex_d8.hex_d6.Thm_GlobalTheory_FibreProj_DetPol_pol_eq_zero_of_mem_lowDeg
-- name    : GlobalTheory.FibreProj.DetPol.pol_eq_zero_of_mem_lowDeg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:14:38.243916+00:00
-- url     : https://prove2.me/theorems/d8d6bff9-6842-52d3-a491-47298061188a
-- title:
--   Det Pol: pol eq zero of mem low Deg
-- statement:
--   The Det Pol construction uses the pol eq zero of mem low Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDetHermitianSumZero.lean#L109-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDetHermitianSumZero.lean#L109-L137

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDetHermitianSumZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option autoImplicit false
open GlobalTheory GlobalTheory.FibreProj GlobalTheory.FibreProj.DetPol
variable (α β : Type) [Fintype α] [Fintype β]
variable {α β}

theorem GlobalTheory.FibreProj.DetPol.pol_eq_zero_of_mem_lowDeg {k : ℕ} (hk : k < Fintype.card β) {g : (α ⊕ β → ℤ) → ℂ}
    (hg : g ∈ lowDeg α β k) : ∀ L : ℂ →ₗ[ℝ] ℝ, pol (fun n => L (g n)) = 0 := by sorry
