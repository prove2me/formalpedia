-- Prove2me | Theorems.hex_82.hex_db.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_lamF_smul
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.lamF_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:10:39.74753+00:00
-- url     : https://prove2.me/theorems/82db39bb-9664-4c45-b25d-199b737d85d4
-- title:
--   Heights On Quotient Lemmas: lam F smul
-- statement:
--   The Heights On Quotient Lemmas construction uses the lam F smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L232-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L232-L239

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.lamF_smul (hA : D.Ax) (T : ℝ) (γ δ : PG F) (y : D.Y) (h : y ∈ D.LamF T γ) :
    δ • y ∈ D.LamF T (δ * γ * δ⁻¹) := by sorry
