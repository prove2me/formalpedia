-- Prove2me | Theorems.hex_be.hex_15.Thm_GlobalTheory_T_unitaryIrrep_comp_conj_iso_dual
-- name    : GlobalTheory.T.unitaryIrrep_comp_conj_iso_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:22:29.93994+00:00
-- url     : https://prove2.me/theorems/be15d2d8-f4e6-53cd-bd14-405e2a9f1976
-- title:
--   T: unitary Irrep comp conj iso dual
-- statement:
--   The T construction uses the unitary Irrep comp conj iso dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryIrrepCompConjIsoDualStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryIrrepCompConjIsoDualStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrrepCompConjIsoDual
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_42.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrrepCompConjIsoDualStatement
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_OneFunctional_Iso_dual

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

theorem GlobalTheory.T.unitaryIrrep_comp_conj_iso_dual : ∀ (n : ℕ), 0 < n → ∀ lam : DomWeight n, Iso ((irr n lam).comp (conjU n) : Representation ℂ (U n) (nablaSq ℂ n lam)) (irr n lam.dual) := by sorry
