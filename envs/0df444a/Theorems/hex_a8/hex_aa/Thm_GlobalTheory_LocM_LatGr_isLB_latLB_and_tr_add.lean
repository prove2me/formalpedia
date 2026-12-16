-- Prove2me | Theorems.hex_a8.hex_aa.Thm_GlobalTheory_LocM_LatGr_isLB_latLB_and_tr_add
-- name    : GlobalTheory.LocM.LatGr.isLB_latLB_and_tr_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:15:33.763154+00:00
-- url     : https://prove2.me/theorems/a8aac7a1-4e14-5df6-8f00-eb73a252773d
-- title:
--   Lat Gr: is LB lat LB and tr add
-- statement:
--   The Lat Gr construction uses the is LB lat LB and tr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLBLatLBAndTrAdd.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLBLatLBAndTrAdd.lean#L108-L115

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_d3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
open GlobalTheory.LocM.LatGr

theorem GlobalTheory.LocM.LatGr.isLB_latLB_and_tr_add : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ),
    p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), ∀ (Z B : Mdl Y i₀) (L : Lat B),
    HasLatFlags Z L → (∀ (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ),
      ∃ a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val) →
    (∀ e, (latLB Z L e).IsLB) ∧ ∀ (q q' : LatChart Z L) (e e' : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ),
      q.tr q' (e + e') = q.tr q' e * q.tr q' e' := by sorry
