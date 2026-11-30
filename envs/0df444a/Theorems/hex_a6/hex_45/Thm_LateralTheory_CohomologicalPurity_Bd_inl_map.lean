-- Prove2me | Theorems.hex_a6.hex_45.Thm_LateralTheory_CohomologicalPurity_Bd_inl_map
-- name    : LateralTheory.CohomologicalPurity.Bd.inl_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:48.645542+00:00
-- url     : https://prove2.me/theorems/a6452b9c-9a23-5243-bb42-d7b2ef4fecb6
-- title:
--   Bd: inl map
-- statement:
--   The Bd construction uses the inl map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBdCut.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBdCut.lean#L98-L99

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd

theorem LateralTheory.CohomologicalPurity.Bd.inl_map {P' P : Arrow Spc} (φ : P' ⟶ P) : dbl.inl P' ≫ dbl.map φ = φ.right ≫ dbl.inl P := by sorry
