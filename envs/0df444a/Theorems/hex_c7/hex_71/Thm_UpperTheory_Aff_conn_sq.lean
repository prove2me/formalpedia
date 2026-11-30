-- Prove2me | Theorems.hex_c7.hex_71.Thm_UpperTheory_Aff_conn_sq
-- name    : UpperTheory.Aff.conn_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:26:42.500692+00:00
-- url     : https://prove2.me/theorems/c771adaa-fa3b-5598-af6d-d2fea8beffd0
-- title:
--   Aff: conn sq
-- statement:
--   The Aff construction uses the conn sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L311-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L311-L325

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff
variable (D : Type) [CommRing D]
variable {D}
variable (D)
open LateralTheory.E.t_E6Cut
variable {R : Type} [CommRing R] (F : Shv R)

theorem UpperTheory.Aff.conn_sq (c : ℤ) {A B A' B' : Spc} (f : A ⟶ B) (f' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B') (h : f ≫ v = u ≫ f')
    (hu : Eqv R u F) (hv : Eqv R v F) : Conn R F c f ↔ Conn R F c f' := by sorry
