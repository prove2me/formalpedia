-- Prove2me | Theorems.hex_56.hex_f2.Thm_P2M_GlobalTheory_ZH_TwSec___eq_b4188f5c84f4
-- name    : P2M_GlobalTheory_ZH_TwSec___eq_b4188f5c84f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:15:48.243252+00:00
-- url     : https://prove2.me/theorems/56f2d154-62e1-499e-a1e5-78731f56ade6
-- title:
--   P2 M Global Theory ZH Tw Sec   eq b4188f5c84f4: P2 M Global Theory ZH Tw Sec   eq b4188f5c84f4
-- statement:
--   The P2 M Global Theory ZH Tw Sec   eq b4188f5c84f4 construction uses the P2 M Global Theory ZH Tw Sec   eq b4188f5c84f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L420-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L420-L426

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {k : Type} [Field k] (Φ : FibPre k) (d : ℕ) (α : Φ.E.X)
variable {Φ d α}
variable {N : ℕ} (π : Φ.Pol N) (α)
variable (d)
variable {α d}

theorem P2M_GlobalTheory_ZH_TwSec___eq_b4188f5c84f4 (i : Fin 2) : ψ α π i = (ρ π).left ≫
    ![(snd (Out.baseOver (Sp k)) π.PB.A).left, (Out.translPt π.PB.A (π.c α)).left] i := by sorry

alias «GlobalTheory».«ZH».«TwSec».«ψ_eq» := P2M_GlobalTheory_ZH_TwSec___eq_b4188f5c84f4
