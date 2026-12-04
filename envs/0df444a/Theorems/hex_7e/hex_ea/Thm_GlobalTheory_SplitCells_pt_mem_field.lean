-- Prove2me | Theorems.hex_7e.hex_ea.Thm_GlobalTheory_SplitCells_pt_mem_field
-- name    : GlobalTheory.SplitCells.pt_mem_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:17:13.762047+00:00
-- url     : https://prove2.me/theorems/7eeabf4e-ff8a-508a-8c9a-45059f6dc540
-- title:
--   Split Cells: pt mem field
-- statement:
--   The Split Cells construction uses the pt mem field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L79-L82

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.SplitCells
variable {R : Type} [CommRing R] {N r : ℕ}
variable {Q : Matrix (Fin (N + 1)) (Fin (r + 1)) R} {Q' : Matrix (Fin (r + 1)) (Fin (N + 1)) R} (h : Q' * Q = 1)
include h
omit h

theorem GlobalTheory.SplitCells.pt_mem_field {m K : Type} [Field K] (c : R →+* K) (w : Fin (N + 1) → K) (hw) (y : Sp K)
    (M : Matrix m (Fin (N + 1)) R) (k : m) :
    pt c w hw y ∈ Proj.basicOpen (grading R N) (lin (M k)) ↔ (M.map c).mulVec w k ≠ 0 := by sorry
