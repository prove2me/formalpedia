-- Prove2me | Theorems.hex_ae.hex_13.Thm_GlobalTheory_SplitCells_isImmersion_cell
-- name    : GlobalTheory.SplitCells.isImmersion_cell
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:40.092267+00:00
-- url     : https://prove2.me/theorems/ae13c323-09a4-53d3-9d5c-406ae50f5311
-- title:
--   Split Cells: is Immersion cell
-- statement:
--   The Split Cells construction uses the is Immersion cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L37-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L37-L61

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

theorem GlobalTheory.SplitCells.isImmersion_cell (c : Fin (r + 1)) (hv) :
    IsImmersion (pt (C : R →+* MvPolynomial (Fin r) R) ((Q.map C).mulVec (tv R c)) hv) := by sorry
