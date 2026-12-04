-- Prove2me | Theorems.hex_74.hex_1e.Thm_GlobalTheory_FockIsotypic_rename_fockSubst
-- name    : GlobalTheory.FockIsotypic.rename_fockSubst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:32.423151+00:00
-- url     : https://prove2.me/theorems/741ef314-83b0-5f82-8316-ddebfdcce414
-- title:
--   Fock Isotypic: rename fock Subst
-- statement:
--   The Fock Isotypic construction uses the rename fock Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FischerInnerFormFockSubstitutionUnitaryInvariant.lean#L31-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FischerInnerFormFockSubstitutionUnitaryInvariant.lean#L31-L57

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

theorem GlobalTheory.FockIsotypic.rename_fockSubst (p : D.what₂.Tau → ℕ) (U : GlobalTheory.ExportSeries.GLR D n) (P : PolF D m n) :
    rename (flat (FVar D m n)) (GlobalTheory.ExportSeries.fockSubst p U P) =
      ReciprocityTheory.PGsh.rowSubst (fockMat p U) (rename (flat (FVar D m n)) P) := by sorry
