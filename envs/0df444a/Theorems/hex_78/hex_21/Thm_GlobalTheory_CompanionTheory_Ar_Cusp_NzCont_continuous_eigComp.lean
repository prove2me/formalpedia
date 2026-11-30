-- Prove2me | Theorems.hex_78.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_NzCont_continuous_eigComp
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.NzCont.continuous_eigComp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:00.715706+00:00
-- url     : https://prove2.me/theorems/782143b0-f928-5664-93a9-225cc5590320
-- title:
--   Nz Cont: continuous eig Comp
-- statement:
--   The Nz Cont construction uses the continuous eig Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousCuspNormFamily.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousCuspNormFamily.lean#L100-L109

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousCuspNormFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.NzCont
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.NzCont.continuous_eigComp (R : X → RiemLat E g Λ) (hP : ∀ v, Continuous fun x => (R x).P v)
    (s : 𝓞 E →+* ℂ) (u : Λ) : Continuous fun x => eigComp (R x).B s ((R x).P u) := by sorry
