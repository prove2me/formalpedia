-- Prove2me | Theorems.hex_cd.hex_72.Thm_GlobalTheory_CompanionTheory_LocalField_exists_uniformiser
-- name    : GlobalTheory.CompanionTheory.LocalField.exists_uniformiser
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:51:23.522229+00:00
-- url     : https://prove2.me/theorems/cd726fec-4336-470e-b6ed-b9bc98ae9769
-- title:
--   Local Field: exists uniformiser
-- statement:
--   The Local Field construction uses the exists uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniformiser.lean#L4-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniformiser.lean#L4-L33

import Mathlib
import Definitions.hex_da.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalField

theorem GlobalTheory.CompanionTheory.LocalField.exists_uniformiser (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    ∃ ϖ : k, ∃ hϖ : ϖ ∈ (ValuativeRel.valuation k).integer, ϖ ≠ 0 ∧ ValuativeRel.valuation k (ϖ) < 1 ∧ (∀ x : k, ValuativeRel.valuation k (x) < 1 → ValuativeRel.valuation k (x) ≤ ValuativeRel.valuation k (ϖ)) ∧ Irreducible (⟨ϖ, hϖ⟩ : (ValuativeRel.valuation k).integer) := by sorry
