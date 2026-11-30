-- Prove2me | Theorems.hex_99.hex_d8.Thm_GlobalTheory_ZH_TwSec_cob_add
-- name    : GlobalTheory.ZH.TwSec.cob_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:16:17.311737+00:00
-- url     : https://prove2.me/theorems/99d834b2-ebf3-4632-9ef4-fc87582d320f
-- title:
--   Tw Sec: cob add
-- statement:
--   The Tw Sec construction uses the cob add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L208-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L208-L213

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
variable {S Z : Scheme.{0}} (E : SplitExt S)

theorem GlobalTheory.ZH.TwSec.cob_add (χ χ' : E.X) : Cob (fun p : ((E.O (χ + χ')).L.ι × (E.O χ).L.ι) × (E.O χ').L.ι =>
      (E.O (χ + χ')).L.U p.1.1 ⊓ (E.O χ).L.U p.1.2 ⊓ (E.O χ').L.U p.2)
    (fun y p q => tr (E.O (χ + χ')).L (𝟙 _) y p.1.1 q.1.1 * (tr (E.O χ).L (𝟙 _) y p.1.2 q.1.2)⁻¹ *
      (tr (E.O χ').L (𝟙 _) y p.2 q.2)⁻¹) := by sorry
