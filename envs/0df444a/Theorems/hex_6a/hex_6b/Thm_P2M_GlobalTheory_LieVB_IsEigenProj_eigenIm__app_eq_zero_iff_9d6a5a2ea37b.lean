-- Prove2me | Theorems.hex_6a.hex_6b.Thm_P2M_GlobalTheory_LieVB_IsEigenProj_eigenIm__app_eq_zero_iff_9d6a5a2ea37b
-- name    : P2M_GlobalTheory_LieVB_IsEigenProj_eigenIm__app_eq_zero_iff_9d6a5a2ea37b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:18.037927+00:00
-- url     : https://prove2.me/theorems/6a6b9cfd-cbd5-5a3d-953d-129a89066ceb
-- title:
--   P2 M Global Theory Lie VB Is Eigen Proj eigen Im  app eq zero iff 9d6a5a2ea37b: P2 M Global Theory Lie VB Is Eigen Proj eigen Im  app eq zero iff 9d6a5a2ea37b
-- statement:
--   The P2 M Global Theory Lie VB Is Eigen Proj eigen Im  app eq zero iff 9d6a5a2ea37b construction uses the P2 M Global Theory Lie VB Is Eigen Proj eigen Im  app eq zero iff 9d6a5a2ea37b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToBidualDualMapEigenImageInclusion.lean#L426-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToBidualDualMapEigenImageInclusion.lean#L426-L432

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEquivariantToBidual
import Definitions.hex_2c.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualDualMapEigenImageInclusion
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC structureModule)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.LieVB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {O : Type} [CommRing O]
variable (ρ : O →+* End F) (σ : O →+* Γ(X, ⊤))
variable {ρ σ}
open GlobalTheory.LieVB.IsEigenProj
variable {ε : F ⟶ F} {D : Γ(X, ⊤)} (h : IsEigenProj ρ σ ε D)
include h
variable [Mono (cartierDualToBidual F)]
variable (hD : IsRegularFn D)
include hD

theorem P2M_GlobalTheory_LieVB_IsEigenProj_eigenIm__app_eq_zero_iff_9d6a5a2ea37b {V : X.Opens} {s : Γ(F, V)} :
    (eigenImπ ρ σ).app V s = 0 ↔ ε.app V s = 0 := by sorry

alias «GlobalTheory».«LieVB».«IsEigenProj».«eigenImπ_app_eq_zero_iff» := P2M_GlobalTheory_LieVB_IsEigenProj_eigenIm__app_eq_zero_iff_9d6a5a2ea37b
