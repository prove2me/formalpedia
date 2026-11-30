-- Prove2me | Theorems.hex_d5.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_lieOf_linInd
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.lieOf_linInd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:59:32.702118+00:00
-- url     : https://prove2.me/theorems/d5f45c29-faa9-55e1-a476-2dfb4f01b04d
-- title:
--   Lin: lie Of lin Ind
-- statement:
--   The Lin construction uses the lie Of lin Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspDataOfFamily.lean#L211-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspDataOfFamily.lean#L211-L223

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable (R : RiemLat E g Λ)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.lieOf_linInd {s : 𝓞 E →+* ℂ} {m : ℕ} (h : Module.finrank ℂ (eigSp R.B s) = m) {ρ : ℕ}
    (v : Fin ρ → Λ) (hl : LinearIndependent ℂ fun a => eigComp R.B s (R.P (v a))) :
    LinearIndependent ℂ fun a => lieOf R s m (v a) := by sorry
