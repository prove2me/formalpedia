-- Prove2me | Theorems.hex_95.hex_1b.Thm_GlobalTheory_CompanionTheory_QuadPlace_split_or_inert_of_unramified
-- name    : GlobalTheory.CompanionTheory.QuadPlace.split_or_inert_of_unramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:23.136976+00:00
-- url     : https://prove2.me/theorems/951be6db-811d-5053-a3f3-b79423639808
-- title:
--   Quad Place: split or inert of unramified
-- statement:
--   The Quad Place construction uses the split or inert of unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitOrInertOfUnramified.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitOrInertOfUnramified.lean#L13-L36

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuadPlace

theorem GlobalTheory.CompanionTheory.QuadPlace.split_or_inert_of_unramified : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ v : Ad3.Pl, (∀ (w : Ad3.K.PlK K) [w.asIdeal.LiesOver v.asIdeal], w.asIdeal.ramificationIdx (𝓞 ℚ) = 1) → (∃ w₁ w₂ : Ad3.K.PlK K, w₁.asIdeal.LiesOver v.asIdeal ∧ w₂.asIdeal.LiesOver v.asIdeal ∧ w₁ ≠ w₂) ∨ (∃ (w : Ad3.K.PlK K) (_ : w.asIdeal.LiesOver v.asIdeal), (∀ w' : Ad3.K.PlK K, w'.asIdeal.LiesOver v.asIdeal → w' = w) ∧ Module.finrank (Ad3.Qv v) (Ad3.K.Kv K w) = 2 ∧ GroundTheory.LocalField.ord (algebraMap (Ad3.Qv v) (Ad3.K.Kv K w) (unifUnit (Ad3.Qv v) : Ad3.Qv v)) = 1) := by sorry
