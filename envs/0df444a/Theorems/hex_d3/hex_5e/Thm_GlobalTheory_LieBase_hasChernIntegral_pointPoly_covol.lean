-- Prove2me | Theorems.hex_d3.hex_5e.Thm_GlobalTheory_LieBase_hasChernIntegral_pointPoly_covol
-- name    : GlobalTheory.LieBase.hasChernIntegral_pointPoly_covol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:03:48.895621+00:00
-- url     : https://prove2.me/theorems/d35e81e8-a8fd-52e6-8045-016fa41414e8
-- title:
--   Lie Base: has Chern Integral point Poly covol
-- statement:
--   The Lie Base construction uses the has Chern Integral point Poly covol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralPointPolyCovol.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralPointPolyCovol.lean#L15-L25

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopFormNegativePartEqZeroOfNonnegOnOpenStatement
import Definitions.hex_28.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopPointClassHodgeMetricLieNonnegStatement
import Definitions.hex_93.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricPointClassFormMassEqCovolumeStatement
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralPointPolyCovol
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.LieBase

theorem GlobalTheory.LieBase.hasChernIntegral_pointPoly_covol : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (T : TorModel Y) (F : Type) [Field F] (e : F ≃+* c.F) (σ : c.F →+* ℂ) (U : Formalism.L2.PjFree.Unf Xo c σ (Dw.p + Dw.q)), Formalism.L2.PjFree.GoodEmb c σ → Formalism.L2.PjFree.IsUnf U → ∀ (Φ : FlagTor T.Z e U) (k : U.Comp), ∀ (X : Var F) (j : X.X ⟶ gen T.Z) (f : (Φ.C k).Y.X ⟶ X.X) (f₀ : EigFrame T.Z (constF e X) (genericPt X ≫ j ≫ genι T.Z)) (Eb : Fr (ratOf X) Dw.mult 0) (A₀ : Mat Dw.mult X.Fn) (hj : j ≫ genStr T.Z ≫ spMap e.toRingHom = X.str), IsLieBase e (Φ.C k) X j f f₀ Eb A₀ → HasChernIntegral Eb (openPart j) (lieGram e U hj f₀ A₀) (pointPoly H Dw) (GlobalTheory.TrueCx.covol (U.X k)) := by sorry
