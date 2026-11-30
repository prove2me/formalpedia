-- Prove2me | Theorems.hex_c3.hex_59.Thm_GlobalTheory_LoopC_WMem_mem_orth
-- name    : GlobalTheory.LoopC.WMem.mem_orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:43:29.423101+00:00
-- url     : https://prove2.me/theorems/c359408e-4638-599b-867b-c05cf5a56ae4
-- title:
--   WMem: mem orth
-- statement:
--   The WMem construction uses the mem orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectors.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectors.lean#L48-L50

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_98.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsExtra
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectors
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.WMem

theorem GlobalTheory.LoopC.WMem.mem_orth {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E)
    (U : Submodule E S.V) (v : S.V) : v ∈ orth S U ↔ ∀ p ∈ U, S.hT p v = 0 := by sorry
