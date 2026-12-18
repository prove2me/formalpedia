-- Prove2me | Theorems.hex_9d.hex_0f.Thm_GlobalTheory_OmegaCoord_coeff_eq_zero_of_mem_sq
-- name    : GlobalTheory.OmegaCoord.coeff_eq_zero_of_mem_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:42:43.769482+00:00
-- url     : https://prove2.me/theorems/9d0f5346-66e1-53a4-a224-ac810b7eb354
-- title:
--   Omega Coord: coeff eq zero of mem sq
-- statement:
--   The Omega Coord construction uses the coeff eq zero of mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantDifferentialsConnectedPDivGroupCoordina.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantDifferentialsConnectedPDivGroupCoordina.lean#L18-L33

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_00.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitCotangentClassPowerSeriesEvalAtNilpotentStatement
import Definitions.hex_35.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionsEqSeriesInChartStatement
import Definitions.hex_18.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDifferentialsConnectedPDivGroupCoordina
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.OmegaCoord
variable {k : Type} [CommRing k] {d : ℕ}

theorem GlobalTheory.OmegaCoord.coeff_eq_zero_of_mem_sq {g : MvPowerSeries (Fin d) k}
    (hg : g ∈ RingHom.ker (constantCoeff (R := k) (σ := Fin d)) ^ 2) (α : Fin d →₀ ℕ)
    (hα : α.degree < 2) : coeff α g = 0 := by sorry
