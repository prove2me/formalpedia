-- Prove2me | Theorems.hex_b2.hex_87.Thm_GlobalTheory_FockKFinStep_lin_expand
-- name    : GlobalTheory.FockKFinStep.lin_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:55:21.736004+00:00
-- url     : https://prove2.me/theorems/b287a0c1-b385-5c0d-af05-00d3648f5f8e
-- title:
--   Fock KFin Step: lin expand
-- statement:
--   The Fock KFin Step construction uses the lin expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalArchimedeanSchwartzFockOperator.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalArchimedeanSchwartzFockOperator.lean#L9-L15

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.FockKFinStep
open GlobalTheory.ThK.EvAt0.PolD LineDeriv

theorem GlobalTheory.FockKFinStep.lin_expand {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ι : Type} [Fintype ι]
    (B : Module.Basis ι ℝ (κ → mixedEmbedding.mixedSpace F)) (b x : κ → mixedEmbedding.mixedSpace F) :
    lin b x = ∑ j, (B.repr b j : ℂ) * lin (B j) x := by sorry
