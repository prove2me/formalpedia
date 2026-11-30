-- Prove2me | Theorems.hex_a0.hex_d2.Thm_Formalism_L2_Th1_B_Fib_clauseSum
-- name    : Formalism.L2.Th1.B.Fib.clauseSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:06:04.161241+00:00
-- url     : https://prove2.me/theorems/a0d2cda8-5ced-5b63-b692-b10f0f799f85
-- title:
--   Fib: clause Sum
-- statement:
--   The Fib construction uses the clause Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/FibreIntegerInstanceHolds.lean#L183-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/FibreIntegerInstanceHolds.lean#L183-L210

import Mathlib
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_f2.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IntegerEndomorphismInstance
import Definitions.hex_b7.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalI
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_9a.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_FibreIntegerInstanceHolds
import Theorems.hex_7c.hex_3c.Thm_Formalism_L2_Th1_F_halfShift
import Theorems.hex_fd.hex_3e.Thm_Formalism_L2_Th1_F_isogenyP
import Theorems.hex_e2.hex_f5.Thm_Formalism_L2_Th1_F_taylor_ring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Fib
open PowerSeries
open Formalism.L2.Th1.F (MulStable IsKerReps taylor0 pSeries taylor_ring isogenyP halfShift)
open Formalism.L2.Th1.F.TaylorWp
open Formalism.L2.Th1.F.EndoZ

theorem Formalism.L2.Th1.B.Fib.clauseSum (L : PeriodPair) (α ω₀ : ℂ) (S Sq : Finset ℂ) (hα : α ≠ 0) (hm : MulStable L α)
    (hS : IsKerReps L α S) (hω : ω₀ ∈ L.lattice) (ht : ω₀ / 2 ∉ L.lattice)
    (hq : IsHalfFibre L α (ω₀ / 2) Sq) :
    C (α ^ 2) * rescale α (taylor0 fun z => L.weierstrassP (z + ω₀ / 2))
      = ∑ Q : Sq, ((taylor0 fun z => L.weierstrassP (z + (Q : ℂ)))
          + taylor0 fun z => L.weierstrassP (z - (Q : ℂ))) - C (∑ P ∈ S, L.weierstrassP P) := by sorry
