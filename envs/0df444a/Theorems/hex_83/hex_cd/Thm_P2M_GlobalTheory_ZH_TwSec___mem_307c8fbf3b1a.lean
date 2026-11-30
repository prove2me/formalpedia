-- Prove2me | Theorems.hex_83.hex_cd.Thm_P2M_GlobalTheory_ZH_TwSec___mem_307c8fbf3b1a
-- name    : P2M_GlobalTheory_ZH_TwSec___mem_307c8fbf3b1a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:15:04.625168+00:00
-- url     : https://prove2.me/theorems/83cdf847-f6dd-46b0-a401-fce84411105f
-- title:
--   P2 M Global Theory ZH Tw Sec   mem 307c8fbf3b1a: P2 M Global Theory ZH Tw Sec   mem 307c8fbf3b1a
-- statement:
--   The P2 M Global Theory ZH Tw Sec   mem 307c8fbf3b1a construction uses the P2 M Global Theory ZH Tw Sec   mem 307c8fbf3b1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L436-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L436-L441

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

theorem P2M_GlobalTheory_ZH_TwSec___mem_307c8fbf3b1a (n : ℕ) (j : Fin 2 → π.PB.L.ι) (y : Φ.E.B.left) (hy : y ∈ (tw d α π).U j) :
    (ρ π).left y ∈ (Out.twistLB π.PB.A π.PB.L n (π.c α)).U j := by sorry

alias «GlobalTheory».«ZH».«TwSec».«ρ_mem» := P2M_GlobalTheory_ZH_TwSec___mem_307c8fbf3b1a
