-- Prove2me | Theorems.hex_b8.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme___injective_d54df80208b2
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme___injective_d54df80208b2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:14:21.434601+00:00
-- url     : https://prove2.me/theorems/b8eac68b-702d-4b0a-9da8-03402bf8accc
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme   injective d54df80208b2: P2 M Ground Theory Heights  Heights Proj Scheme   injective d54df80208b2
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme   injective d54df80208b2 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme   injective d54df80208b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean#L29-L29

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

theorem P2M_GroundTheory_Heights__Heights_ProjScheme___injective_d54df80208b2 : Function.Injective X.ι.base := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«ι_injective» := P2M_GroundTheory_Heights__Heights_ProjScheme___injective_d54df80208b2
