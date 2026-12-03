-- Prove2me | Theorems.hex_63.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_maDensity_nonneg_ca9848f5e724
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_maDensity_nonneg_ca9848f5e724
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:09:48.627472+00:00
-- url     : https://prove2.me/theorems/63cb1370-c7e5-5e46-b631-81623ba7a41b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos ma Density nonneg ca9848f5e724: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos ma Density non
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos ma Density nonneg ca9848f5e724 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos ma Density nonneg ca9848f5e724 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefOnGenericOfSemipos.lean#L25-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefOnGenericOfSemipos.lean#L25-L55

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_32.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FrechetDerivEvaluation
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefOnGenericOfSemipos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_maDensity_nonneg_ca9848f5e724 {P P0 W : Ideal (MRing ι)} {A : HermLine ι} (hP0 : P0 ≤ P) (hPW : P ≤ W)
    (hs : IsSemipositiveRel P0 P A) {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (1 + 1) → ℂ)}
    {y : Fin 1 → ℂ} {w : ((k : K) → ι k) → ℂ} {γ : (Fin 1 → ℂ) → (Σ k, ι k) → ℂ}
    (h : IsSheet W Ψ y w γ) :
    0 ≤ maDensity (fun _ y' => Real.log (A.h (γ y'))) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefOnGenericOfSemipos».«maDensity_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_maDensity_nonneg_ca9848f5e724
