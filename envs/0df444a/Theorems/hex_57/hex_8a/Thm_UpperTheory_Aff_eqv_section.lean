-- Prove2me | Theorems.hex_57.hex_8a.Thm_UpperTheory_Aff_eqv_section
-- name    : UpperTheory.Aff.eqv_section
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:41.711544+00:00
-- url     : https://prove2.me/theorems/578adffb-ef6a-576f-95c2-efe8d839f357
-- title:
--   Aff: eqv section
-- statement:
--   The Aff construction uses the eqv section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L302-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L302-L309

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

theorem UpperTheory.Aff.eqv_section {E E' : Spc} (s : E ⟶ E') (p : E' ⟶ E) (h : s ≫ p = 𝟙 E) (hp : Eqv R p F) : Eqv R s F := by sorry
