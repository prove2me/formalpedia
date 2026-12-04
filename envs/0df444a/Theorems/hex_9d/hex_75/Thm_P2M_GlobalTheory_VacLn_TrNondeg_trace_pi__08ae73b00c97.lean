-- Prove2me | Theorems.hex_9d.hex_75.Thm_P2M_GlobalTheory_VacLn_TrNondeg_trace_pi__08ae73b00c97
-- name    : P2M_GlobalTheory_VacLn_TrNondeg_trace_pi__08ae73b00c97
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:02:37.943728+00:00
-- url     : https://prove2.me/theorems/9d75c08d-f3e7-5871-95f8-c0797f787758
-- title:
--   P2 M Global Theory Vac Ln Tr Nondeg trace pi  08ae73b00c97: P2 M Global Theory Vac Ln Tr Nondeg trace pi  08ae73b00c97
-- statement:
--   The P2 M Global Theory Vac Ln Tr Nondeg trace pi  08ae73b00c97 construction uses the P2 M Global Theory Vac Ln Tr Nondeg trace pi  08ae73b00c97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTracePairingBilinearNondegenerate.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTracePairingBilinearNondegenerate.lean#L11-L20

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
noncomputable section
open GlobalTheory GlobalTheory.VacLn GlobalTheory.VacLn.TrNondeg

theorem P2M_GlobalTheory_VacLn_TrNondeg_trace_pi__08ae73b00c97 {R : Type} [Field R] {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ c, CommRing (E c)] [∀ c, Algebra R (E c)] [∀ c, Module.Finite R (E c)]
    (x : ∀ c, E c) : Algebra.trace R (∀ c, E c) x = ∑ c, Algebra.trace R (E c) (x c) := by sorry

alias «GlobalTheory».«VacLn».«TrNondeg».«trace_pi'» := P2M_GlobalTheory_VacLn_TrNondeg_trace_pi__08ae73b00c97
