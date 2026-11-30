-- Prove2me | Theorems.hex_5f.hex_ae.Thm_PositivityTheory_Xgn_JetKernelRank_ker_dvd
-- name    : PositivityTheory.Xgn.JetKernelRank.ker_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:57:41.820123+00:00
-- url     : https://prove2.me/theorems/5fae256e-388c-5da5-9635-d13d4cadca25
-- title:
--   Jet Kernel Rank: ker dvd
-- statement:
--   The Jet Kernel Rank construction uses the ker dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankMultiplicationCharP.lean#L702-L754
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankMultiplicationCharP.lean#L702-L754

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
noncomputable section
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD TensorProduct
variable {k : Type} [Field k]
variable {G : Over (Sp k)} [GrpObj G] {f : G ⟶ G} {A : Type} [CommRing A] [Algebra k A]
variable {κ : Ov k A ⟶ G} (h₁ : κ ≫ f = 1)
  (h₂ : ∀ (T : Over (Sp k)) (x : T ⟶ G), x ≫ f = 1 → ∃! y : T ⟶ Ov k A, y ≫ κ = x)
include h₁ h₂
open Algebra.TensorProduct

theorem PositivityTheory.Xgn.JetKernelRank.ker_dvd [IsCommMonObj G] [IsMonHom f] [IsAlgClosed k] [Module.Finite k A] (p : ℕ) [Fact p.Prime] [CharP k p]
    {r s : ℕ} (Δ : A →ₐ[k] A ⊗[k] A) (hΔ : hm Δ ≫ κ = (hm includeLeft ≫ κ) * (hm includeRight ≫ κ))
    (ε : A →ₐ[k] k) (hε : hm ε ≫ κ = 1)
    (u : Fin r → A) (hf : ∀ i, Δ (u i) = u i ⊗ₜ[k] 1 + 1 ⊗ₜ[k] u i) (hf0 : ∀ i, ε (u i) = 0)
    (hfi : LinearIndependent k u)
    (D : Fin s → A →ₗ[k] k) (hD : ∀ i a b, D i (a * b) = ε a * D i b + D i a * ε b)
    (hli : LinearIndependent k D) (h0 : ∀ i j, D i (u j) = 0) : p ^ (r + s) ∣ Module.finrank k A := by sorry
