-- Prove2me | Theorems.hex_ae.hex_b0.Thm_GlobalTheory_FlagZ_smoothOfRelativeDimension_str_of_cells
-- name    : GlobalTheory.FlagZ.smoothOfRelativeDimension_str_of_cells
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:37:17.948476+00:00
-- url     : https://prove2.me/theorems/aeb0d17b-0c1c-5cbf-a4cc-3bb32333860d
-- title:
--   Flag Z: smooth Of Relative Dimension str of cells
-- statement:
--   The Flag Z construction uses the smooth Of Relative Dimension str of cells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFlagSmoothArithmetic.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFlagSmoothArithmetic.lean#L15-L30

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_1e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersionStatement
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCellStatement
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))

theorem GlobalTheory.FlagZ.smoothOfRelativeDimension_str_of_cells (ho : ∀ w, IsOpenImmersion (cell a l w))
    (hc : ∀ x : Part a l, ∃ w, x ∈ Set.range (cell a l w)) :
    SmoothOfRelativeDimension (Nat.card (CellVar a l)) (str a l) := by sorry
