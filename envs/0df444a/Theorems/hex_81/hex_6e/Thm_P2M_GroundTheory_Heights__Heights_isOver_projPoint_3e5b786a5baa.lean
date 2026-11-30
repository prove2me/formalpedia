-- Prove2me | Theorems.hex_81.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_isOver_projPoint_3e5b786a5baa
-- name    : P2M_GroundTheory_Heights__Heights_isOver_projPoint_3e5b786a5baa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:19.873744+00:00
-- url     : https://prove2.me/theorems/816e1655-99e2-5b45-88fd-11946034465f
-- title:
--   P2 M Ground Theory Heights  Heights is Over proj Point 3e5b786a5baa: P2 M Ground Theory Heights  Heights is Over proj Point 3e5b786a5baa
-- statement:
--   The P2 M Ground Theory Heights  Heights is Over proj Point 3e5b786a5baa construction uses the P2 M Ground Theory Heights  Heights is Over proj Point 3e5b786a5baa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L22-L23

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A : Type u} [CommRing A] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_isOver_projPoint_3e5b786a5baa (ρ : A →+* ℂ) (v : CP N) : IsOver ρ v.rep (projPoint ρ v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isOver_projPoint» := P2M_GroundTheory_Heights__Heights_isOver_projPoint_3e5b786a5baa
