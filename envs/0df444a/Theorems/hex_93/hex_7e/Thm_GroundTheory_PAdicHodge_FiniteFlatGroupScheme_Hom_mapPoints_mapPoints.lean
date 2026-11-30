-- Prove2me | Theorems.hex_93.hex_7e.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_mapPoints
-- name    : GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_mapPoints
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:48:31.859658+00:00
-- url     : https://prove2.me/theorems/937e43ce-8cd7-5367-aa21-59c45ef2870c
-- title:
--   Hom: map Points map Points
-- statement:
--   The Hom construction uses the map Points map Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L168-L170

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

theorem GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_mapPoints {G G' : FiniteFlatGroupScheme.{u, v} R} (φ : G ⟶ G')
    (f : A →ₐ[R] B) (x : G.Points A) :
    φ.mapPoints B (G.mapPoints f x) = G'.mapPoints f (φ.mapPoints A x) := by sorry
