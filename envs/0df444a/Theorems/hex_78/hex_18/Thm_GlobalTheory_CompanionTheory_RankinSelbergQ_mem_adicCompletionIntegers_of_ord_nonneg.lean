-- Prove2me | Theorems.hex_78.hex_18.Thm_GlobalTheory_CompanionTheory_RankinSelbergQ_mem_adicCompletionIntegers_of_ord_nonneg
-- name    : GlobalTheory.CompanionTheory.RankinSelbergQ.mem_adicCompletionIntegers_of_ord_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:32.805901+00:00
-- url     : https://prove2.me/theorems/78185ee9-79ea-5eab-ab6e-581c5818c00b
-- title:
--   Rankin Selberg Q: mem adic Completion Integers of ord nonneg
-- statement:
--   The Rankin Selberg Q construction uses the mem adic Completion Integers of ord nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftExistence.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftExistence.lean#L17-L24

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField Ad3 Ad3.R
open GroundTheory.Global.RationalSymbol (prime unitAt)
open GroundTheory.Automorphic.GodementSection (adeleAt)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergQ
open DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol

theorem GlobalTheory.CompanionTheory.RankinSelbergQ.mem_adicCompletionIntegers_of_ord_nonneg (v : Pl) {x : Qv v} (hx : x ≠ 0) (h : 0 ≤ ord x) :
    x ∈ v.adicCompletionIntegers ℚ := by sorry
