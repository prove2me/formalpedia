-- Prove2me | Theorems.hex_8d.hex_f1.Thm_GlobalTheory_FormsLocus_VecGerm_gs_map_sum
-- name    : GlobalTheory.FormsLocus.VecGerm.gs_map_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:25.132305+00:00
-- url     : https://prove2.me/theorems/8df122d2-9eb0-5f05-be36-dceb54ab2e07
-- title:
--   Vec Germ: gs map sum
-- statement:
--   The Vec Germ construction uses the gs map sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixTransvectionDiagonalDecomposition.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixTransvectionDiagonalDecomposition.lean#L12-L14

import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
import Definitions.hex_b1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixTransvectionDiagonalDecomposition
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
open GlobalTheory GlobalTheory.FormsLocus GlobalTheory.FormsLocus.VecGerm

theorem GlobalTheory.FormsLocus.VecGerm.gs_map_sum {Y X : Scheme.{0}} (φ : Y ⟶ X) (z : Y) (U : X.Opens) (h : φ z ∈ U) {κ : Type} (t : Finset κ)
    (a b : κ → Γ(X, U)) : gs φ z U (∑ k ∈ t, a k * b k) = ∑ k ∈ t, gs φ z U (a k) * gs φ z U (b k) := by sorry
