-- Prove2me | Theorems.hex_7e.hex_03.Thm_GlobalTheory_LoopC_WMem_eq_zero_of_dual
-- name    : GlobalTheory.LoopC.WMem.eq_zero_of_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:39:35.472138+00:00
-- url     : https://prove2.me/theorems/7e037dc5-e46f-5a59-a2f6-36080b0ae8c9
-- title:
--   WMem: eq zero of dual
-- statement:
--   The WMem construction uses the eq zero of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectors.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectors.lean#L68-L73

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_98.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsExtra
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectors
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

theorem GlobalTheory.LoopC.WMem.eq_zero_of_dual {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E)
    {r : ℕ} (e f : Fin r → S.V) (hef : ∀ i j, S.hT (e i) (f j) = if i = j then 1 else 0) {y : S.V}
    (hy : y ∈ Submodule.span E (Set.range f)) (h : ∀ i, S.hT (e i) y = 0) : y = 0 := by sorry
