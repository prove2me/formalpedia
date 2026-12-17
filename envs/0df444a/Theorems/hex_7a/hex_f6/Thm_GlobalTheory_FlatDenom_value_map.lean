-- Prove2me | Theorems.hex_7a.hex_f6.Thm_GlobalTheory_FlatDenom_value_map
-- name    : GlobalTheory.FlatDenom.value_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:26:54.423763+00:00
-- url     : https://prove2.me/theorems/7af63bb2-542c-5cfd-a000-89feac7a6f51
-- title:
--   Flat Denom: value map
-- statement:
--   The Flat Denom construction uses the value map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrPtOfClosedPoint.lean#L267-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrPtOfClosedPoint.lean#L267-L300

import Mathlib
import Definitions.hex_fe.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimmersionFst
import Definitions.hex_f0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelDomainOverInclusion
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointModelOverDvr
import Definitions.hex_a0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisMapCompatible
import Definitions.hex_2d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSectionCompatibility
import Definitions.hex_cc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrOverHeightOne
import Definitions.hex_30.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropertyOfCodimOneLocalUnits
import Definitions.hex_bf.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitOfDvrUnit
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegralOfFrChg
import Definitions.hex_aa.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMulExpandAlt
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrPtOfClosedPoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatCore GlobalTheory.LineNorm GlobalTheory.FlatModel
noncomputable section
open GlobalTheory GlobalTheory.FlatDenom

theorem GlobalTheory.FlatDenom.value_map : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (R : Type) [CommRing R] (ξ : Sp R ⟶ Y.X) (g : ℕ) (e : Fin g → (Sp (DualNumber R) ⟶ Y.t.G.left)), IsTanBasis Y.t ξ e → ∀ (Z : Comp Xo c) (f : Rul Xo c) (σ₁ σ₂ : E →+* ℂ), DetLaw Z f σ₁ σ₂ → ∀ (U₁ U₂ : Matrix (Fin g) (Fin g) R) (L : Type) [CommRing L] [IsLocalRing L] [Algebra c.F L] (φ : R →+* L) (y : FrPt Xo c L), GlobalTheory.AllWt.ptF y ≫ Y.j = spMap φ ≫ ξ → LiesOn Z y → ∀ (M₁ : Matrix (Fin (Dw.mult σ₁)) (Fin g) L) (C₁ : Matrix (Fin g) (Fin (Dw.mult σ₁)) L) (M₂ : Matrix (Fin (Dw.mult σ₂)) (Fin g) L) (C₂ : Matrix (Fin g) (Fin (Dw.mult σ₂)) L), IsFrameCoord Y ξ e U₁ φ y σ₁ M₁ C₁ → IsFrameCoord Y ξ e U₂ φ y σ₂ M₂ C₂ → ∀ (k : Type) [Field k] [Algebra c.F k] (ι : L →ₐ[c.F] k) (ψ : R →+* k), (∀ a, ψ a = ι (φ a)) → ∀ z : FrPt Xo c k, GlobalTheory.AllWt.ptF z ≫ Y.j = spMap ψ ≫ ξ → ∀ (M₁' : Matrix (Fin (Dw.mult σ₁)) (Fin g) k) (C₁' : Matrix (Fin g) (Fin (Dw.mult σ₁)) k) (M₂' : Matrix (Fin (Dw.mult σ₂)) (Fin g) k) (C₂' : Matrix (Fin g) (Fin (Dw.mult σ₂)) k), IsFrameCoord Y ξ e U₁ ψ z σ₁ M₁' C₁' → IsFrameCoord Y ξ e U₂ ψ z σ₂ M₂' C₂' → ∀ (I : Fin (Dw.mult σ₁) → Fin g) (J : Fin (Dw.mult σ₂) → Fin g), evR Xo c f z * (M₁'.submatrix id I).det * (C₂'.submatrix J id).det = ι (evR Xo c f y * (M₁.submatrix id I).det * (C₂.submatrix J id).det) := by sorry
