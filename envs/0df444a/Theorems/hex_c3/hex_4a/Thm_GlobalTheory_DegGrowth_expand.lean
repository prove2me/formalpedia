-- Prove2me | Theorems.hex_c3.hex_4a.Thm_GlobalTheory_DegGrowth_expand
-- name    : GlobalTheory.DegGrowth.expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:23:38.859717+00:00
-- url     : https://prove2.me/theorems/c34a37af-aecc-53cf-b76d-2e76d0a84354
-- title:
--   Deg Growth: expand
-- statement:
--   The Deg Growth construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoHermLineBundleGeometricDegreePowTensDivPo.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoHermLineBundleGeometricDegreePowTensDivPo.lean#L17-L24

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_63.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoSelfIntersectionPowTensorDivPow
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_ce.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoHermLineBundleGeometricDegreePowTensDivPo
import Theorems.hex_87.hex_9a.Thm_GlobalTheory_SelfInterGrowth_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
noncomputable section
open GlobalTheory GlobalTheory.DegGrowth
open MvPolynomial

theorem GlobalTheory.DegGrowth.expand (Ψ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (D : ℕ) (t : ℝ) :
    Ψ ((X 0 + C t * X 1) ^ D) = ∑ m ∈ Finset.range (D + 1),
      t ^ (D - m) * Ψ (X 0 ^ m * X 1 ^ (D - m) * (D.choose m : MvPolynomial (Fin 2) ℝ)) := by sorry
