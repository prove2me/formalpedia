-- Prove2me | Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
-- name    : GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:48:42.440591+00:00
-- url     : https://prove2.me/theorems/cbbd467a-df9a-55cd-a0cb-d4f4e052f0bb
-- title:
--   Hom: map Points id
-- statement:
--   The Hom construction uses the map Points id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L163-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L163-L163

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]
variable (G : FiniteFlatGroupScheme.{u, v} R)
variable {A : Type w} {B : Type w'} {C : Type*} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]

theorem GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id : (𝟙 G : G ⟶ G).mapPoints A = MonoidHom.id _ := by sorry

attribute [defeq] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
