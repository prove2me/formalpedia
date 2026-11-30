-- Prove2me | Theorems.hex_62.hex_da.Thm_GlobalTheory_T_trace_eval_origin_eq_fibre_trace
-- name    : GlobalTheory.T.trace_eval_origin_eq_fibre_trace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:40:46.589156+00:00
-- url     : https://prove2.me/theorems/62daa39d-e52c-55cb-9dac-e3e8e2703bc5
-- title:
--   T: trace eval origin eq fibre trace
-- statement:
--   The T construction uses the trace eval origin eq fibre trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceEvalOriginEqFibreTraceStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceEvalOriginEqFibreTraceStatement.lean#L11-L12

import Mathlib
import Definitions.hex_01.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEvalOriginEqFibreTrace
import Mathlib
import Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_4b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverChartSmoothNormal
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRingStatement
import Definitions.hex_a7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEvalOriginEqFibreTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trace_eval_origin_eq_fibre_trace : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ ev : rA k x {0} →ₐ[k] k, RingHom.ker ev = Ideal.span (Set.range fun j : Fin d => (⟨x j.succ / x 0, Algebra.subset_adjoin ⟨0, Finset.mem_singleton_self 0, j.succ, rfl⟩⟩ : rA k x {0})) → ∀ (h : rB k K x {0}) (a : rA k x {0}), (a : F) = Algebra.trace F K (h : K) → ev a = Algebra.trace k ((rB k K x {0}) ⧸ (Ideal.span (Set.range fun j : Fin d => (⟨_, tco_mem k K x j⟩ : (rB k K x {0}))))) (Ideal.Quotient.mk _ h) := by sorry
