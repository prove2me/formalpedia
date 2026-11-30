-- Prove2me | Theorems.hex_6c.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_grassmannianHeightZTwo_hypotheses_ba844bada428
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_grassmannianHeightZTwo_hypotheses_ba844bada428
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:16:29.619597+00:00
-- url     : https://prove2.me/theorems/6c6ae592-8c97-5424-be9d-95fffd64fceb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line grassmannian Height ZTwo hypotheses ba844bada428: P2 M Ground Theory Heights  Heights Lower Bound Free Line grassmannian Height ZTwo hypothese
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line grassmannian Height ZTwo hypotheses ba844bada428 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line grassmannian Height ZTwo hypotheses ba844bada428 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FlagIndices.lean#L122-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FlagIndices.lean#L122-L133

import Mathlib
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
import Definitions.hex_42.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineMu
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_11.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices_InstFintypeFlIdx
import Definitions.hex_89.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDimX
import Definitions.hex_08.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsZhangLowerX
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
variable {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_grassmannianHeightZTwo_hypotheses_ba844bada428 :
    2 ≤ 2 ∧ 1 ≤ 1 ∧ 1 ≤ 2 - 1 ∧ 0 < Jint Unit 2 1 (-1) ∧
    ∀ Z : Matrix (Fin (2 - 1)) (Fin 1) ℂ, (∀ a b, ‖Z a b‖ = 1) →
      1 / 2 * Real.log (1 + Z * Z.conjTranspose).det.re ≤ 1 / 2 * Real.log 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«grassmannianHeightZTwo_hypotheses» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_grassmannianHeightZTwo_hypotheses_ba844bada428
