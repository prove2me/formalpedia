-- Prove2me | Theorems.hex_a6.hex_75.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_toCuspData_7f17cbc69c36
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_toCuspData_7f17cbc69c36
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:26:21.286109+00:00
-- url     : https://prove2.me/theorems/a6751801-cd0a-51e1-afed-6986bcc33fde
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data to Cusp Data 7f17cbc69c36: P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data to Cusp Data 7f17
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data to Cusp Data 7f17cbc69c36 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data to Cusp Data 7f17cbc69c36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L125-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L125-L125

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
variable {D : ComponentData II Ψ K ι Ω E} {O abelian₂ : Type} [CommRing O] [AddCommGroup abelian₂] [Module O abelian₂]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_toCuspData_7f17cbc69c36 (C : CuspDataOn D D.Xo O abelian₂) : CuspDataOn.ofCuspData C.toCuspData = C := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«CuspDataOn».«ofCuspData_toCuspData» := P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_toCuspData_7f17cbc69c36
