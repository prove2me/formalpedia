-- Prove2me | Theorems.hex_85.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_smul_8b3f39e06d12
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_smul_8b3f39e06d12
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:28.9907+00:00
-- url     : https://prove2.me/theorems/85a3c5d9-9ddb-59ab-9172-e524ae2cbd21
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk smul 8b3f39e06d12: P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk smul 8b3f39e06d12
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk smul 8b3f39e06d12 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk smul 8b3f39e06d12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L201-L206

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
variable {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
open GroundTheory.Heights₂.Heights.ProjScheme
variable (X : ProjScheme A N)

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_smul_8b3f39e06d12 {p : X.X} (h : IsOver ρ w (X.ι.base p)) {c : ℂ} (hc : c ≠ 0) :
    X.evalStalk (h.smul hc) = X.evalStalk h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«evalStalk_smul» := P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_smul_8b3f39e06d12
