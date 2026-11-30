-- Prove2me | Theorems.hex_a7.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_free_transport
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.free_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:19:47.488126+00:00
-- url     : https://prove2.me/theorems/a71b012d-344d-5181-aee5-52f3082a054b
-- title:
--   Eval Exists: free transport
-- statement:
--   The Eval Exists construction uses the free transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeExtendScalars.lean#L141-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeExtendScalars.lean#L141-L171

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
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
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.free_transport {Ω W J K C X A : Type} [Field Ω] [AddCommGroup W] [Module Ω W] [Fintype J] [Fintype K]
    (B : Module.Basis J Ω W) (T : Module.Basis K Ω W) (R R' : Subring Ω) (hR : R ≤ R')
    (hBT : Submodule.span R (Set.range B) = Submodule.span R (Set.range T))
    (L : Submodule R' W) (hB : ∀ j, B j ∈ L) (hT : ∀ q, T q ∈ L)
    [Field C] [AddCommGroup X] [Module C X] [CommRing A] [Algebra A C] [Module A X] [IsScalarTower A C X]
    (F : Module.Basis J C X) (ψ : R' →+* C) (ev : L →ₛₗ[ψ] X) (hF : ∀ j, ev ⟨B j, hB j⟩ = F j)
    (hψ : ∀ r : R, ψ ⟨r, hR r.2⟩ ∈ (algebraMap A C).range) :
    LinearIndependent C (fun q => ev ⟨T q, hT q⟩) ∧
      Submodule.span A (Set.range F) = Submodule.span A (Set.range fun q => ev ⟨T q, hT q⟩) := by sorry
