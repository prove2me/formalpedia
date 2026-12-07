-- Prove2me | Theorems.hex_ae.hex_71.Thm_GlobalTheory_T_finiteDimensional_archimedeanSchwartzFockOperatorSpan
-- name    : GlobalTheory.T.finiteDimensional_archimedeanSchwartzFockOperatorSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:22:38.490579+00:00
-- url     : https://prove2.me/theorems/ae712f65-f778-5c9a-8425-af512a06567b
-- title:
--   T: finite Dimensional archimedean Schwartz Fock Operator Span
-- statement:
--   The T construction uses the finite Dimensional archimedean Schwartz Fock Operator Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalArchimedeanSchwartzFockOperatorStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalArchimedeanSchwartzFockOperatorStatement.lean#L6-L8

import Mathlib
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperator
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_archimedeanSchwartzFockOperatorSpan : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (P : Submodule ℂ (SInf F κ)),
    FiniteDimensional ℂ P → FiniteDimensional ℂ (GlobalTheory.FockKFin.dStep P) := by sorry
