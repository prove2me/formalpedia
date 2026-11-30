-- Prove2me | Theorems.hex_b0.hex_75.Thm_GlobalTheory_PD_prod_ratio_inv_mem
-- name    : GlobalTheory.PD.prod_ratio_inv_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:30:48.841158+00:00
-- url     : https://prove2.me/theorems/b075307d-65e4-5ad5-990f-7294c2007e44
-- title:
--   PD: prod ratio inv mem
-- statement:
--   The PD construction uses the prod ratio inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryChartHodgeMatrix.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryChartHodgeMatrix.lean#L54-L57

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_06.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverRingLocalizationChart
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
import Definitions.hex_49.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStandardOpenCoordinateRingIffLocalizationCharStatement
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_ef.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryChartHodgeMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD
variable {k : Type} [Field k] {F K : Type} [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K]
  [IsScalarTower k F K] {d : ℕ} {x : Fin (d + 1) → F}

theorem GlobalTheory.PD.prod_ratio_inv_mem (I : Finset (Fin (d + 1))) (i : Fin (d + 1)) : (∏ j ∈ I, x j / x i)⁻¹ ∈ rA k x I := by sorry
