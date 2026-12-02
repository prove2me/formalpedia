-- Prove2me | Theorems.hex_62.hex_c5.Thm_LateralTheory_E_SimplicialPieceRelations_relY_conj
-- name    : LateralTheory.E.SimplicialPieceRelations.relY_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:55:56.882147+00:00
-- url     : https://prove2.me/theorems/62c5506c-47b8-54c9-b3ac-9de472654cda
-- title:
--   Simplicial Piece Relations: rel Y conj
-- statement:
--   The Simplicial Piece Relations construction uses the rel Y conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceRelations.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceRelations.lean#L35-L38

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_90.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.SimplicialPieceRelations
variable {R : Type} [CommRing R]

theorem LateralTheory.E.SimplicialPieceRelations.relY_conj (F : Shv R) (n : ℤ) {A B A' B' : HC R} (g : A ⟶ B) (g' : A' ⟶ B') (a : A ≅ A') (b : B ≅ B')
    (h : g ≫ b.hom = a.hom ≫ g') : Tri.RelY (Yres R F) n g ↔ Tri.RelY (Yres R F) n g' := by sorry
