-- Prove2me | Theorems.hex_da.hex_8f.Thm_GlobalTheory_ThetaPol_form_eq_herm
-- name    : GlobalTheory.ThetaPol.form_eq_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:30.115892+00:00
-- url     : https://prove2.me/theorems/da8f2508-2ee3-59ad-8a6d-5449ab8dce8f
-- title:
--   Theta Pol: form eq herm
-- statement:
--   The Theta Pol construction uses the form eq herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartFramedTheta.lean#L90-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartFramedTheta.lean#L90-L121

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_23.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivOfExp
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfFst
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataLinearChart
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Definitions.hex_5c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEqCexpQuadraticOfEquivalentFactors
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_8d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFramedTheta
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat InducesPolarisation cov per herm riem)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology MonoidalCategory
open scoped ContDiff CategoryTheory.Obj MonObj ComplexOrder
open GlobalTheory GlobalTheory.ThetaPol

theorem GlobalTheory.ThetaPol.form_eq_herm {g : ℕ} {τ H M : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) (hH : H.PosDef)
    (h : M * ((2 : ℂ) • τ.map fun t => (t.im : ℂ)) * Mᴴ = HermFrame.dualGram (((1 / 2 : ℝ) : ℂ) • H))
    (z w : Fin g → ℂ) : HermFrame.form H (M *ᵥ z) (M *ᵥ w) = herm τ z w := by sorry
