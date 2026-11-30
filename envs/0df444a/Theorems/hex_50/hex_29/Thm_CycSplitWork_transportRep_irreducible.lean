-- Prove2me | Theorems.hex_50.hex_29.Thm_CycSplitWork_transportRep_irreducible
-- name    : CycSplitWork.transportRep_irreducible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:07:55.297736+00:00
-- url     : https://prove2.me/theorems/50296f30-25b1-455d-bc70-6d4acf6f3125
-- title:
--   Cyc Split Work: transport Rep irreducible
-- statement:
--   The Cyc Split Work construction uses the transport Rep irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean#L25-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean#L25-L57

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]

theorem CycSplitWork.transportRep_irreducible {V : Type} [AddCommGroup V] [Module L V] {n : ℕ}
    (e : V ≃ₗ[L] (Fin n → L)) (σ : Representation L G V) (hσ : σ.IsIrreducible) :
    (transportRep e σ).IsIrreducible := by sorry
