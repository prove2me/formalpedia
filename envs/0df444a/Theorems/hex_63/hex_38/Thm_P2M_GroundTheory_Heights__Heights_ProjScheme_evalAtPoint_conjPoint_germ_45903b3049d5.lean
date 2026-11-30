-- Prove2me | Theorems.hex_63.hex_38.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalAtPoint_conjPoint_germ_45903b3049d5
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_evalAtPoint_conjPoint_germ_45903b3049d5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:23.497133+00:00
-- url     : https://prove2.me/theorems/633866ee-1b20-535a-a153-3db3bf2da4bf
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme eval At Point conj Point germ 45903b3049d5: P2 M Ground Theory Heights  Heights Proj Scheme eval At Point conj Point germ 45903b3049d5
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme eval At Point conj Point germ 45903b3049d5 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme eval At Point conj Point germ 45903b3049d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean#L62-L73

import Mathlib
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Definitions.hex_77.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FinrankFibreAtOfIsInvertibleSheaf
import Definitions.hex_f6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexFibre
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ} (X : ProjScheme A N) {ρ : A →+* ℂ}

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_evalAtPoint_conjPoint_germ_45903b3049d5 (x : X.complexPoints ρ) {U : X.X.Opens} (hx : X.point x ∈ U)
    (hx' : X.point (X.conjPoint ρ x) ∈ U) (f : ringOn X.X U) :
    X.evalAtPoint (X.conjPoint ρ x) (germR hx' f) = starRingEnd ℂ (X.evalAtPoint x (germR hx f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«evalAtPoint_conjPoint_germ» := P2M_GroundTheory_Heights__Heights_ProjScheme_evalAtPoint_conjPoint_germ_45903b3049d5
