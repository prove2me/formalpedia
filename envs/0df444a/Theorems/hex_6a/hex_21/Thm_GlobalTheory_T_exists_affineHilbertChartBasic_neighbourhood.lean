-- Prove2me | Theorems.hex_6a.hex_21.Thm_GlobalTheory_T_exists_affineHilbertChartBasic_neighbourhood
-- name    : GlobalTheory.T.exists_affineHilbertChartBasic_neighbourhood
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:21.930136+00:00
-- url     : https://prove2.me/theorems/6a21f56d-7765-5a1a-934e-9d2adeba0604
-- title:
--   T: exists affine Hilbert Chart Basic neighbourhood
-- statement:
--   The T construction uses the exists affine Hilbert Chart Basic neighbourhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineHilbertChartBasicNeighbourhoodStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineHilbertChartBasicNeighbourhoodStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHilbertChartBasicNeighbourhood
import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHilbertChartBasicNeighbourhoodStatement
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

theorem GlobalTheory.T.exists_affineHilbertChartBasic_neighbourhood : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (z : Z), ∃ (σ : Fin r ↪ Fin N) (U : Z.Opens), z ∈ U ∧ GlobalTheory.HilbAff.Basic A B e σ ((GlobalTheory.HilbAff.functor A B r).map U.ι.op y) := by sorry
