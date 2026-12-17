-- Prove2me | Theorems.hex_87.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_HcptFlat_flat_dual
-- name    : GlobalTheory.CompanionTheory.Ar.HcptFlat.flat_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:01:34.093704+00:00
-- url     : https://prove2.me/theorems/87e8ea05-dbaa-56c0-9cb1-73b25c657b27
-- title:
--   Hcpt Flat: flat dual
-- statement:
--   The Hcpt Flat construction uses the flat dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptBaseChangeCompatible.lean#L269-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptBaseChangeCompatible.lean#L269-L420

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_da.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompatStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_0a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosedStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_5b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NotInFibreOfIsUnit
import Definitions.hex_44.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeVectorBundlePullbackStatement
import Definitions.hex_42.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMapStatement
import Definitions.hex_c4.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackActionStatement
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionPullbackStatement
import Definitions.hex_06.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapOfFieldExtensionStatement
import Definitions.hex_52.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceFieldExtensionStatement
import Definitions.hex_69.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderActionStatement
import Definitions.hex_99.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralElementRegularStatement
import Definitions.hex_a9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentIdealLocalGeneratorStatement
import Definitions.hex_a6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentScaledLatticeExtensionStatement
import Definitions.hex_cf.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObjectStatement
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_5f.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateOmegaCoherentStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_47.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairingStatement
import Definitions.hex_bb.hex_87.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPoint
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoords
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointComponentLocalRing
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_a4.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptBaseChangeCompatible
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HcptFlat
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {i : Ω →+* Ω'} {R : Subring Ω} {R' : Subring Ω'} {φ : R →+* R'}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V'] {j : V →+ V'} {r T m : ℕ}
  {b : Fin r → V}

theorem GlobalTheory.CompanionTheory.Ar.HcptFlat.flat_dual (hφ : φ.Flat) (hφi : ∀ a, (φ a : Ω') = i a) (hj : IsExtOver i j)
    (hsp : Submodule.span Ω' (Set.range j) = ⊤) (jd : Module.Dual Ω V →+ Module.Dual Ω' V')
    (hjd : ∀ w e, jd w (j e) = i (w e)) (hb : LinearIndependent Ω b) (hbs : Submodule.span Ω (Set.range b) = ⊤)
    (f : Fin T → V →ₗ[Ω] V) (f' : Fin T → V' →ₗ[Ω'] V') (hf : ∀ t e, f' t (j e) = j (f t e))
    (hfL : ∀ t k, f t (b k) ∈ Submodule.span R (Set.range b)) (W : Submodule Ω V) (W' : Submodule Ω' V')
    (hW : W = ⨅ t, LinearMap.ker (f t)) (hW' : W' = ⨅ t, LinearMap.ker (f' t))
    (ω : Submodule R (Module.Dual Ω V)) (ω' : Submodule R' (Module.Dual Ω' V')) (g : Fin m → Module.Dual Ω V)
    (hg : ω = Submodule.span R (Set.range g)) (hω' : ω' = Submodule.span R' (jd '' (ω : Set (Module.Dual Ω V))))
    (hgR : ∀ a l, g a (b l) ∈ R) (N : ℕ) (hN : (N : Ω) ≠ 0)
    (hNω : ∀ u : Module.Dual Ω V, (∀ l, u (b l) ∈ R) → (N : Ω) • u ∈ ω) :
    Submodule.span R' {e | e ∈ W' ∧ ∀ w ∈ ω', w e ∈ R'} =
      Submodule.span R' (j '' (Submodule.span R {e | e ∈ W ∧ ∀ w ∈ ω, w e ∈ R} : Set V)) := by sorry
