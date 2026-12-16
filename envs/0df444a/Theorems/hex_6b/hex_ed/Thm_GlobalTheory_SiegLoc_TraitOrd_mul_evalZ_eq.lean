-- Prove2me | Theorems.hex_6b.hex_ed.Thm_GlobalTheory_SiegLoc_TraitOrd_mul_evalZ_eq
-- name    : GlobalTheory.SiegLoc.TraitOrd.mul_evalZ_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:41:56.475727+00:00
-- url     : https://prove2.me/theorems/6bedbc0c-44fd-596f-b6dc-23e274b24700
-- title:
--   Trait Ord: mul eval Z eq
-- statement:
--   The Trait Ord construction uses the mul eval Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyProperExtension.lean#L119-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyProperExtension.lean#L119-L151

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionClosedPoint
import Definitions.hex_bf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorPullback
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Definitions.hex_d3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialFormOnChartRing
import Definitions.hex_8c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditions
import Definitions.hex_2f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrLiftFiniteCoverStatement
import Definitions.hex_e3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelPullbackDvrExtensionStatement
import Definitions.hex_2e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationDataNormalRingStatement
import Definitions.hex_5e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidifiedSymmetricLineBundleGroupPullbackStatement
import Definitions.hex_3e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalPolarizationOfMumfordBundleSiegelFibreStatement
import Definitions.hex_92.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformisationBaseChangeWithCoordinatesStatement
import Definitions.hex_7d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationLineBundleUnifIsoStatement
import Definitions.hex_dd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnifPolarizationSquareIsoStatement
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtension
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory.LN GlobalTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SiegLoc GlobalTheory.SiegLoc.TraitOrd

theorem GlobalTheory.SiegLoc.TraitOrd.mul_evalZ_eq (φ : InvFun ℤ) {X X' : Type} [AddCommGroup X] [Module.Finite ℤ X] [AddCommGroup X'] [Module.Finite ℤ X']
    (ε : X ≃+ X') {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X'} (hγ : IsCone id φ γ) (n : ℕ) (be : LinearMap.BilinForm ℤ X)
    (hbe : ∀ y z, be y z = be z y) {r : ℕ} (hr : r ≠ 0) (w : Fin m → ℕ)
    (h : ∀ y, (r : ℤ) * be y y = ∑ i, (w i : ℤ) * (n * γ i (ε y) (ε y))) :
    r * φ.evalZ be = ∑ i, (w i : ℝ) * φ.evalZ ((n : ℤ) • γ i) := by sorry
