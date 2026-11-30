-- Prove2me | Theorems.hex_53.hex_de.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_of_pos_20ee9aca1e16
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_of_pos_20ee9aca1e16
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:28.881529+00:00
-- url     : https://prove2.me/theorems/53de8c37-a0d8-5da8-9ba0-29474b85aaf4
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme mem base Section of pos 20ee9aca1e16: P2 M Ground Theory Heights  Heights Proj Scheme mem base Section of pos 20ee9aca1e16
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme mem base Section of pos 20ee9aca1e16 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme mem base Section of pos 20ee9aca1e16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPointsBase.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPointsBase.lean#L61-L72

import Mathlib
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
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
open scoped LinearAlgebra.Projectivization NumberField
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable (A : Type u) [CommRing A] (N : ℕ)
variable {A N}

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_of_pos_20ee9aca1e16 (p : Spec (.of A)) {f : MvPolynomial (Fin (N + 1)) A} {n : ℕ}
    (hn : 0 < n) (hf : f ∈ ProjSpace.grading A N n) :
    f ∈ ((baseSection A N).base p).asHomogeneousIdeal ↔
      MvPolynomial.eval (Pi.single 0 1) f ∈ p.asIdeal := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«mem_baseSection_of_pos» := P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_of_pos_20ee9aca1e16
