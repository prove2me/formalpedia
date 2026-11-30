-- Prove2me | Theorems.hex_75.hex_e1.Thm_GlobalTheory_T_affineHilbertCoordinateMap_restrict_bijective
-- name    : GlobalTheory.T.affineHilbertCoordinateMap_restrict_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:57.257116+00:00
-- url     : https://prove2.me/theorems/75e16e13-cac2-5cdf-96f7-e465eb3ec429
-- title:
--   T: affine Hilbert Coordinate Map restrict bijective
-- statement:
--   The T construction uses the affine Hilbert Coordinate Map restrict bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertCoordinateMapRestrictBijectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertCoordinateMapRestrictBijectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapRestrictBijective
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_03.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapRestrictBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affineHilbertCoordinateMap_restrict_bijective : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (U : Z.Opens) (W : U.toScheme.Opens), Function.Bijective (GlobalTheory.HilbAff.coord A B e σ y (U.ι ''ᵁ W)) → Function.Bijective (GlobalTheory.HilbAff.coord A B e σ ((GlobalTheory.HilbAff.functor A B r).map U.ι.op y) W) := by sorry
