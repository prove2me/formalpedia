-- Prove2me | Theorems.hex_52.hex_5b.Thm_GlobalTheory_WeilL2Words_StdArch_evI_arch1
-- name    : GlobalTheory.WeilL2Words.StdArch.evI_arch1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:02:52.393503+00:00
-- url     : https://prove2.me/theorems/525bc94a-c9e1-5f7e-8c8e-a49028c05bbd
-- title:
--   Std Arch: ev I arch1
-- statement:
--   The Std Arch construction uses the ev I arch1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStandardArchimedeanAddCharOfIsStandardTraceAde.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStandardArchimedeanAddCharOfIsStandardTraceAde.lean#L21-L23

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_79.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStandardArchimedeanAddCharOfIsStandardTraceAde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.WeilL2Words GlobalTheory.WeilL2Words.StdArch

theorem GlobalTheory.WeilL2Words.StdArch.evI_arch1 (F : Type) [Field F] [NumberField F] (z : mixedEmbedding.mixedSpace F) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (GlobalTheory.WeilL2Words.arch1 F z) = z := by sorry
