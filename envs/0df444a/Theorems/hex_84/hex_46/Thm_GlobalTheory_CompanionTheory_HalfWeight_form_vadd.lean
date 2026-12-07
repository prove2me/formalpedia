-- Prove2me | Theorems.hex_84.hex_46.Thm_GlobalTheory_CompanionTheory_HalfWeight_form_vadd
-- name    : GlobalTheory.CompanionTheory.HalfWeight.form_vadd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:32.874594+00:00
-- url     : https://prove2.me/theorems/84465b9d-ba31-5fd7-9ed4-c597933ff86d
-- title:
--   Half Weight: form vadd
-- statement:
--   The Half Weight construction uses the form vadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldedIdentityOf.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldedIdentityOf.lean#L13-L25

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_2b.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldedIdentityOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight

theorem GlobalTheory.CompanionTheory.HalfWeight.form_vadd {k N : ℕ} {χ : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) (k : ℤ)} {a : ℕ → ℂ}
    (hf : IsForm k N χ f a) (z : ℍ) : f ((1 : ℝ) +ᵥ z) = f z := by sorry
