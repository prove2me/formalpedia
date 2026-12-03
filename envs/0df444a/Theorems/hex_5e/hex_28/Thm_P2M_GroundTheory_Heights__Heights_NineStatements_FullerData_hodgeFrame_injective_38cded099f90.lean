-- Prove2me | Theorems.hex_5e.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeFrame_injective_38cded099f90
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeFrame_injective_38cded099f90
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:31:48.40815+00:00
-- url     : https://prove2.me/theorems/5e28847f-eb28-5bfc-be33-d2903b833ec0
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Fuller Data hodge Frame injective 38cded099f90: P2 M Ground Theory Heights  Heights Nine Statements Fuller Data hodge Frame injective 38cded099f90
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Fuller Data hodge Frame injective 38cded099f90 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Fuller Data hodge Frame injective 38cded099f90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/HodgeFrameInjective.lean#L62-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/HodgeFrameInjective.lean#L62-L79

import Mathlib
import Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
import Definitions.hex_a7.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PowLeSqrtDetGram
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
import Definitions.hex_91.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeFrameInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeFrame_injective_38cded099f90 {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo) : Function.Injective (D.hodgeFrame z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FullerData».«hodgeFrame_injective» := P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeFrame_injective_38cded099f90
