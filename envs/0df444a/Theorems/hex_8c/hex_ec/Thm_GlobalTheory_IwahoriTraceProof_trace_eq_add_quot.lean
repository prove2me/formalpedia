-- Prove2me | Theorems.hex_8c.hex_ec.Thm_GlobalTheory_IwahoriTraceProof_trace_eq_add_quot
-- name    : GlobalTheory.IwahoriTraceProof.trace_eq_add_quot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:12:42.213991+00:00
-- url     : https://prove2.me/theorems/8cec45a8-706c-5d5e-9f1b-14c76df31e47
-- title:
--   Iwahori Trace Proof: trace eq add quot
-- statement:
--   The Iwahori Trace Proof construction uses the trace eq add quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IwahoriTraceOfBorelCasselman.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IwahoriTraceOfBorelCasselman.lean#L19-L38

import Mathlib
import Definitions.hex_2d.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IwahoriDoubleCosets
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_43.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriangularOneAddMat
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open GlobalTheory GlobalTheory.IwahoriTraceProof

theorem GlobalTheory.IwahoriTraceProof.trace_eq_add_quot {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) {v : V} (hv : v ≠ 0) {c : ℂ} (hc : f v = c • v)
    (g : (V ⧸ Submodule.span ℂ {v}) →ₗ[ℂ] V ⧸ Submodule.span ℂ {v})
    (hg : ∀ x, g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x)) :
    LinearMap.trace ℂ V f = c + LinearMap.trace ℂ _ g := by sorry
