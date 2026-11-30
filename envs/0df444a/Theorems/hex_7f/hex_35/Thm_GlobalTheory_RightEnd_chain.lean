-- Prove2me | Theorems.hex_7f.hex_35.Thm_GlobalTheory_RightEnd_chain
-- name    : GlobalTheory.RightEnd.chain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:43:19.374957+00:00
-- url     : https://prove2.me/theorems/7f35d1e6-8309-5e7f-a385-b3c69fd205f0
-- title:
--   Right End: chain
-- statement:
--   The Right End construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L31-L44

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.RightEnd.chain (z : Module.End ℂ V) (c : ℂ) (N : ℕ) (S : Fin (N + 1) → Submodule ℂ V) (i : ℕ) :
    ∀ (d : ℕ) (h : i + d < N + 1), (∀ t : Fin N, i ≤ t → t < i + d →
      ∃ q : ℂ[X], q.eval c ≠ 0 ∧ ∀ w ∈ S t.succ, aeval z q w ∈ S t.castSucc) →
      ∃ q : ℂ[X], q.eval c ≠ 0 ∧ ∀ w ∈ S ⟨i + d, h⟩, aeval z q w ∈ S ⟨i, by omega⟩ := by sorry
