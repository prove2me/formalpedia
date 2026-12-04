-- Prove2me | Theorems.hex_b9.hex_9a.Thm_GlobalTheory_SplitCells_fix_of_not_mem
-- name    : GlobalTheory.SplitCells.fix_of_not_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:50:31.288953+00:00
-- url     : https://prove2.me/theorems/b99a7d0c-177a-5748-aaff-36e88ac4fab4
-- title:
--   Split Cells: fix of not mem
-- statement:
--   The Split Cells construction uses the fix of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L85-L93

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

theorem GlobalTheory.SplitCells.fix_of_not_mem {K : Type} [Field K] (c : R →+* K) (w : Fin (N + 1) → K) (hw) (y : Sp K)
    (H : ∀ k, pt c w hw y ∉ Proj.basicOpen (grading R N) (lin (res Q Q' k))) :
    (Q.map c).mulVec ((Q'.map c).mulVec w) = w := by sorry
