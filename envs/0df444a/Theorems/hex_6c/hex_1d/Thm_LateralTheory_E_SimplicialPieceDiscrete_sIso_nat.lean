-- Prove2me | Theorems.hex_6c.hex_1d.Thm_LateralTheory_E_SimplicialPieceDiscrete_sIso_nat
-- name    : LateralTheory.E.SimplicialPieceDiscrete.sIso_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:07.618161+00:00
-- url     : https://prove2.me/theorems/6c1da72a-e467-565a-beb5-c0c193ebb33e
-- title:
--   Simplicial Piece Discrete: s Iso nat
-- statement:
--   The Simplicial Piece Discrete construction uses the s Iso nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceDiscrete.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceDiscrete.lean#L43-L50

import Definitions.hex_90.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceRelations
import Definitions.hex_04.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.SimplicialPieceRelations SimplicialObject SimplicialObject.Augmented
open LateralTheory LateralTheory.E LateralTheory.E.SimplicialPieceDiscrete
variable (R : Type) [CommRing R]
variable {R}

theorem LateralTheory.E.SimplicialPieceDiscrete.sIso_nat {A B : Shv R} (φ : A ⟶ B) :
    HomologicalComplex.extendMap ((ChainComplex.single₀ (Shv R)).map φ) ComplexShape.embeddingDownNat ≫ (sIso B).hom =
      (sIso A).hom ≫ (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map φ := by sorry
