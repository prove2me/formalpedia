-- Prove2me | Theorems.hex_96.hex_01.Thm_GlobalTheory_LoopC_WMem_iXY_mem
-- name    : GlobalTheory.LoopC.WMem.iXY_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:06.513695+00:00
-- url     : https://prove2.me/theorems/9601bf58-d257-5de9-b516-04c5ef6a03e8
-- title:
--   WMem: i XY mem
-- statement:
--   The WMem construction uses the i XY mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectors.lean#L75-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectors.lean#L75-L117

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_98.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsExtra
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectors
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.LoopC.WMem.iXY_mem (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D)
    (he : F0.e = D.sp.hypE) (hs : IsSplit D F0 Λ) (σ : (D.sp.X 0).V)
    (hσ : σ ∈ L0X D Λ (lf D F0)) : D.sp.iXY 0 σ ∈ Λ := by sorry
