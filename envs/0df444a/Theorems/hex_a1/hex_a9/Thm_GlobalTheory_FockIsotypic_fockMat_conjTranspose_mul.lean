-- Prove2me | Theorems.hex_a1.hex_a9.Thm_GlobalTheory_FockIsotypic_fockMat_conjTranspose_mul
-- name    : GlobalTheory.FockIsotypic.fockMat_conjTranspose_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:28.106487+00:00
-- url     : https://prove2.me/theorems/a1a9dfaf-e154-5806-9a7b-ca074f9fb9b5
-- title:
--   Fock Isotypic: fock Mat conj Transpose mul
-- statement:
--   The Fock Isotypic construction uses the fock Mat conj Transpose mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FischerInnerFormFockSubstitutionUnitaryInvariant.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FischerInnerFormFockSubstitutionUnitaryInvariant.lean#L82-L88

import Mathlib
import Definitions.hex_5d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FisSelfReNonneg
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FischerInnerFormFockSubstitutionUnitaryInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Links MvPolynomial Matrix
open scoped Classical
open GlobalTheory GlobalTheory.FockIsotypic
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.FockIsotypic.fockMat_conjTranspose_mul (p : D.what₂.Tau → ℕ) (U : GlobalTheory.ExportSeries.GLR D n)
    (hU : ∀ τ, (U τ).val ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (fockMat (m := m) p U)ᴴ * fockMat p U = 1 := by sorry
