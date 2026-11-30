-- Prove2me | Theorems.hex_7c.hex_e6.Thm_GlobalTheory_CellDec_Unimod_wt_mul_inv
-- name    : GlobalTheory.CellDec.Unimod.wt_mul_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:06.191286+00:00
-- url     : https://prove2.me/theorems/7ce63b9f-5567-5db0-904d-d3b72c40a576
-- title:
--   Unimod: wt mul inv
-- statement:
--   The Unimod construction uses the wt mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HaarMeasureInverseInvariant.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HaarMeasureInverseInvariant.lean#L56-L58

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_9f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HaarMeasureInverseInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CellDec GlobalTheory.CellDec.Unimod
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.CellDec.Unimod.wt_mul_inv (c : Rˣ) {i j : Fin n} {k : ℕ} (h : (j : ℕ) = i + k) :
    (wt c i * (wt c j)⁻¹ : Rˣ) = c ^ k := by sorry
