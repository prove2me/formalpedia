-- Prove2me | Theorems.hex_76.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:15.208414+00:00
-- url     : https://prove2.me/theorems/7649b90c-a487-5f27-bc44-1d5606812522
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements ULog Bound proof de64449d1f00: P2 M Ground Theory Heights  Heights Nine Statements ULog Bound proof de64449d1f00
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements ULog Bound proof de64449d1f00 construction uses the P2 M Ground Theory Heights  Heights Nine Statements ULog Bound proof de64449d1f00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean#L94-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean#L94-L127

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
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
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00 (D : FullerData II Ψ K ι Ω E Em) (hlam : LamOneChart.Statement D)
    (hU : ULamOne.Statement D) (hphi : PhiHomLog.Statement D) : ULogBound.Statement D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ULogBound».«proof» := P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00
