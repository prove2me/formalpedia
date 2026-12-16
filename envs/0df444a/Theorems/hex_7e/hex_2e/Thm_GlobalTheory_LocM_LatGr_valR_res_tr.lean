-- Prove2me | Theorems.hex_7e.hex_2e.Thm_GlobalTheory_LocM_LatGr_valR_res_tr
-- name    : GlobalTheory.LocM.LatGr.valR_res_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:15:28.107584+00:00
-- url     : https://prove2.me/theorems/7e2efe8f-700a-5dda-91c8-b49d2122d3f0
-- title:
--   Lat Gr: val R res tr
-- statement:
--   The Lat Gr construction uses the val R res tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLBLatLBAndTrAdd.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLBLatLBAndTrAdd.lean#L63-L68

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_d3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatGr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
variable (hex : ∀ (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ),
  ∃ a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val)
include hex

theorem GlobalTheory.LocM.LatGr.valR_res_tr (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) {k : Type} [Field k]
    (x : Sp k ⟶ Z.X) {V : Z.X.Opens} (hV : V ≤ q.U ⊓ q'.U) (h : ⊤ ≤ x ⁻¹ᵁ V) {u u' : Vecs Dw (Y Z.i).t k}
    (hu : q.FrameAt x u) (hu' : q'.FrameAt x u') (d : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → k)
    (hd : ∀ σ, Diag (fun i => tanOf (tan_of_flagAt hu'.2.1 σ i)) (fun i => tanOf (tan_of_flagAt hu.2.1 σ i)) (d σ)) :
    valR x V (res hV (q.tr q' e)).val = ∏ σ, ∏ i, d σ i ^ e σ i := by sorry
