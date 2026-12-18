-- Prove2me | Theorems.hex_80.hex_c3.Thm_GlobalTheory_KSInterior_exists_isKS_interior
-- name    : GlobalTheory.KSInterior.exists_isKS_interior
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:35:59.286096+00:00
-- url     : https://prove2.me/theorems/80c37670-46bd-50be-a3fe-7c2e3c83508a
-- title:
--   KSInterior: exists is KS interior
-- statement:
--   The KSInterior construction uses the exists is KS interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerInteriorAffineOpen.lean#L171-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerInteriorAffineOpen.lean#L171-L192

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_e9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechKodairaSpencerClassAbelianTripleStatement
import Definitions.hex_9c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperAmpleKTriv
import Definitions.hex_ed.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHolds
import Definitions.hex_eb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcIntegral
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_f1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfIsTranslate
import Definitions.hex_5a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisMovesAlongSemiAbelianTripleMapStatement
import Definitions.hex_a9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldImageOpenImmersionStatement
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTranslateLiftsSemiAbelianTripleMapStatement
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPullbackLineBundleTransitionEqAppLEStatement
import Definitions.hex_8b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianTripleMapIsOpenImmersionOpensRangeStatement
import Definitions.hex_45.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionEqBasePointStatement
import Definitions.hex_5e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerInteriorAffineOpen
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KSInterior

theorem GlobalTheory.KSInterior.exists_isKS_interior : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (W : Y.X.affineOpens), W.1 ≤ interior Y → ∀ (n : ℕ) (v : Fin n → (Sp (DualNumber Γ(Y.X, W.1)) ⟶ Y.t.G.left)), (∀ i, IsTanAtG Y.t (chart W) (v i)) → (∀ w, IsTanAtG Y.t (chart W) w → ∃! cf : Fin n → Γ(Y.X, W.1), IsCombAtG Y.t (chart W) v cf w) → ∀ D : Derivation ℤ Γ(Y.X, W.1) Γ(Y.X, W.1), ∃ Θ, IsKS Y.t (interior Y) W v D Θ := by sorry
