-- Prove2me | Theorems.hex_c2.hex_b6.Thm_GlobalTheory_T_iso_dual_outer_outer_dual
-- name    : GlobalTheory.T.iso_dual_outer_outer_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:44:20.065334+00:00
-- url     : https://prove2.me/theorems/c2b6f0b4-1c17-5002-94b9-82ac06051676
-- title:
--   T: iso dual outer outer dual
-- statement:
--   The T construction uses the iso dual outer outer dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsoOuterDualStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsoOuterDualStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ca.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoOuterDual
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoOuterDualStatement
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_OneFunctional_Iso_dual
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_OneFunctional_Iso_outer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iso_dual_outer_outer_dual : ∀ (ι G : Type) [Fintype ι] [Group G] (V : ι → Type) [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)] [∀ τ, FiniteDimensional ℂ (V τ)] (ρ : ∀ τ, Representation ℂ G (V τ)), Iso (outer ρ).dual (outer fun τ => (ρ τ).dual) := by sorry
