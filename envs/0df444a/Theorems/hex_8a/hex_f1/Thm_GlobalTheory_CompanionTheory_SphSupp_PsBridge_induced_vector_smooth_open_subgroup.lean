-- Prove2me | Theorems.hex_8a.hex_f1.Thm_GlobalTheory_CompanionTheory_SphSupp_PsBridge_induced_vector_smooth_open_subgroup
-- name    : GlobalTheory.CompanionTheory.SphSupp.PsBridge.induced_vector_smooth_open_subgroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:06:40.301949+00:00
-- url     : https://prove2.me/theorems/8af149ea-6279-5745-bc23-1f1b2395b59e
-- title:
--   Ps Bridge: induced vector smooth open subgroup
-- statement:
--   The Ps Bridge construction uses the induced vector smooth open subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedInPrincipalSeries.lean#L153-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedInPrincipalSeries.lean#L153-L160

import Mathlib
import Definitions.hex_cb.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ExponentSeparationLemma_ExponentSeparation
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_47.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedInPrincipalSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.SplitWeil
open GroundTheory.Automorphic.Spherical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphSupp GlobalTheory.CompanionTheory.SphSupp.PsBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SphSupp.PsBridge.induced_vector_smooth_open_subgroup (ρ : Representation ℂ (Levi k fun _ : Fin n => Unit) ℂ)
    (f : IndSp (points (Fin n)) ρ) :
    ∃ K : Subgroup (GL (Fin n) k), IsOpen (K : Set (GL (Fin n) k)) ∧
      ∀ x ∈ K, ∀ g, f.1.1 (g * x) = f.1.1 g := by sorry
