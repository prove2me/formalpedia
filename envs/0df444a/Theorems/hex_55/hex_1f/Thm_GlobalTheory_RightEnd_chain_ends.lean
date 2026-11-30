-- Prove2me | Theorems.hex_55.hex_1f.Thm_GlobalTheory_RightEnd_chain_ends
-- name    : GlobalTheory.RightEnd.chain_ends
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:42:57.23952+00:00
-- url     : https://prove2.me/theorems/551f9900-c60f-52aa-96ba-5fd0d6f05ab2
-- title:
--   Right End: chain ends
-- statement:
--   The Right End construction uses the chain ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L46-L64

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

theorem GlobalTheory.RightEnd.chain_ends (z : Module.End ℂ V) (c : ℂ) (N : ℕ) (S : Fin (N + 1) → Submodule ℂ V)
    (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤) (t₀ : Fin N)
    (H : ∀ t, t ≠ t₀ → ∃ q : ℂ[X], q.eval c ≠ 0 ∧ ∀ w ∈ S t.succ, aeval z q w ∈ S t.castSucc) :
    (∃ q : ℂ[X], q.eval c ≠ 0 ∧ ∀ w ∈ S t₀.castSucc, aeval z q w = 0) ∧
      ∃ q : ℂ[X], q.eval c ≠ 0 ∧ ∀ w, aeval z q w ∈ S t₀.succ := by sorry
