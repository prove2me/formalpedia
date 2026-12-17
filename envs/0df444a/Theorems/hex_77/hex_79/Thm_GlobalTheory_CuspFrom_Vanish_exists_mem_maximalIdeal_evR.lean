-- Prove2me | Theorems.hex_77.hex_79.Thm_GlobalTheory_CuspFrom_Vanish_exists_mem_maximalIdeal_evR
-- name    : GlobalTheory.CuspFrom.Vanish.exists_mem_maximalIdeal_evR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:37:01.828164+00:00
-- url     : https://prove2.me/theorems/77794b57-f149-5183-949f-7dbf845a7cc5
-- title:
--   Vanish: exists mem maximal Ideal ev R
-- statement:
--   The Vanish construction uses the exists mem maximal Ideal ev R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenframeBaseChangeLocalRings.lean#L187-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenframeBaseChangeLocalRings.lean#L187-L205

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_66.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalHomOfAlgebraic
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Definitions.hex_8d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeBaseChangeLocalRings
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcCM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.CuspFrom
open scoped LaurentSeries
open GlobalTheory GlobalTheory.CuspFrom GlobalTheory.CuspFrom.Vanish
open GlobalTheory.ShFam.Descent GlobalTheory.FlagTan GlobalTheory.AllWt GlobalTheory.Cartier
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}

theorem GlobalTheory.CuspFrom.Vanish.exists_mem_maximalIdeal_evR (hbc : FrameBC Z) {σ : c.F →+* ℂ} {N : ℕ} {U : Formalism.L2.PjFree.Unf Xo c σ N}
    (Φ : FlagTor Z e U) {A k : Type} [CommRing A] [IsDomain A] [ValuationRing A] [Field k] [IsAlgClosed k] [Algebra A k]
    [IsFractionRing A k] [Algebra c.F A] [Algebra c.F k] [IsScalarTower c.F A k]
    (xA : Sp A ⟶ gen Z) (hxA : xA ≫ genStr Z = spMap (algebraMap c.F A))
    (gA : EigFrame Z (algebraMap c.F A) (xA ≫ genι Z)) (z : FrPt Xo c k)
    (hz : GlobalTheory.AllWt.ptF z ≫ Z.jQ = spMap (algebraMap A k) ≫ xA)
    (hu : ∀ τ i, TanRel Z (GlobalTheory.AllWt.ptF z) (z.u τ i) (spMap (dualMap (algebraMap A k)) ≫ gA.v τ i))
    (hbd : xA (IsLocalRing.closedPoint A) ∈ genBd Z) {ex : Ix Dw → ℤ} (hex : ex none = 0) {f : Rul Xo c}
    (hf : f ∈ GlobalTheory.AllWt.secZ Xo c ex)
    (hv : ∀ i, (Φ.C i).Y.vanishOn ((Φ.C i).LEx ex) ((Φ.C i).val f) (Φ.C i).Ybd) :
    ∃ b ∈ IsLocalRing.maximalIdeal A, evR Xo c f z = algebraMap A k b := by sorry
