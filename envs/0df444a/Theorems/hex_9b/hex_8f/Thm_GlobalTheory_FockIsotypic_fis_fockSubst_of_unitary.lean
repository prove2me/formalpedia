-- Prove2me | Theorems.hex_9b.hex_8f.Thm_GlobalTheory_FockIsotypic_fis_fockSubst_of_unitary
-- name    : GlobalTheory.FockIsotypic.fis_fockSubst_of_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:18.14588+00:00
-- url     : https://prove2.me/theorems/9b8fa6c0-fab8-565e-8ed7-11422f4e6b4c
-- title:
--   Fock Isotypic: fis fock Subst of unitary
-- statement:
--   The Fock Isotypic construction uses the fis fock Subst of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FischerInnerFormFockSubstitutionUnitaryInvariant.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FischerInnerFormFockSubstitutionUnitaryInvariant.lean#L90-L95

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

theorem GlobalTheory.FockIsotypic.fis_fockSubst_of_unitary (D : D7) (m n : ℕ) (p : D.what₂.Tau → ℕ) (U : GlobalTheory.ExportSeries.GLR D n)
    (hU : ∀ τ, (U τ).val ∈ Matrix.unitaryGroup (Fin n) ℂ) (P Q : PolF D m n) :
    fis (GlobalTheory.ExportSeries.fockSubst p U P) (GlobalTheory.ExportSeries.fockSubst p U Q) = fis P Q := by sorry
