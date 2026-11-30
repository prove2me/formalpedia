-- Prove2me | Theorems.hex_af.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_continuous_evalAt_b14c8e6562b3
-- name    : P2M_GroundTheory_Heights__Heights_continuous_evalAt_b14c8e6562b3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:40.895891+00:00
-- url     : https://prove2.me/theorems/af0c90f2-6095-4ddf-bd38-76fa9a48076e
-- title:
--   P2 M Ground Theory Heights  Heights continuous eval At b14c8e6562b3: P2 M Ground Theory Heights  Heights continuous eval At b14c8e6562b3
-- statement:
--   The P2 M Ground Theory Heights  Heights continuous eval At b14c8e6562b3 construction uses the P2 M Ground Theory Heights  Heights continuous eval At b14c8e6562b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L84-L89

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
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
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
variable {A : Type*} [CommRing A]

theorem P2M_GroundTheory_Heights__Heights_continuous_evalAt_b14c8e6562b3 (ρ : A →+* ℂ) (f : MvPolynomial (Fin (N + 1)) A) :
    Continuous fun w : Fin (N + 1) → ℂ => evalAt ρ w f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«continuous_evalAt» := P2M_GroundTheory_Heights__Heights_continuous_evalAt_b14c8e6562b3
