-- Prove2me | Theorems.hex_73.hex_2a.Thm_GlobalTheory_CellDens_antidiag_unique
-- name    : GlobalTheory.CellDens.antidiag_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:10.880147+00:00
-- url     : https://prove2.me/theorems/732a7e6e-92a6-5c6c-b7d3-4364d3f3ada3
-- title:
--   Cell Dens: antidiag unique
-- statement:
--   The Cell Dens construction uses the antidiag unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselBigCellCoordinatesUnique.lean#L16-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselBigCellCoordinatesUnique.lean#L16-L70

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockUnitriangularFlagStatement
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_3b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselBigCellCoordinatesUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens

theorem GlobalTheory.CellDens.antidiag_unique {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι → ℕ) (N : ℕ) (u u' A B : Matrix ι ι ℂ)
    (hu : ∀ i j, l j ≤ l i → u i j = (1 : Matrix ι ι ℂ) i j)
    (hu' : ∀ i j, l j ≤ l i → u' i j = (1 : Matrix ι ι ℂ) i j)
    (hA : ∀ i j, l i + l j ≠ N → A i j = 0) (hB : ∀ i j, l i + l j ≠ N → B i j = 0)
    (h : u * A = B * u') : A = B ∧ u * A = A := by sorry
