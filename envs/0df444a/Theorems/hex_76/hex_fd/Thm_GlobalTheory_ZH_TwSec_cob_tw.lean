-- Prove2me | Theorems.hex_76.hex_fd.Thm_GlobalTheory_ZH_TwSec_cob_tw
-- name    : GlobalTheory.ZH.TwSec.cob_tw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:20:47.374595+00:00
-- url     : https://prove2.me/theorems/76fdcb22-f49d-4fac-ad3c-81757fe3332a
-- title:
--   Tw Sec: cob tw
-- statement:
--   The Tw Sec construction uses the cob tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L374-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L374-L411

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

theorem GlobalTheory.ZH.TwSec.cob_tw : Cob (fun p : (tw d α π).ι × Φ.N₀.ι => (tw d α π).U p.1 ⊓ Φ.N₀.U p.2)
    (fun y p q => tr (tw d α π) (𝟙 _) y p.1 q.1 * (cP Φ d α y p.2 q.2)⁻¹) := by sorry
