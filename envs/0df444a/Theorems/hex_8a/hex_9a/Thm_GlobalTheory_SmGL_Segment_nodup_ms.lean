-- Prove2me | Theorems.hex_8a.hex_9a.Thm_GlobalTheory_SmGL_Segment_nodup_ms
-- name    : GlobalTheory.SmGL.Segment.nodup_ms
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:57:30.443127+00:00
-- url     : https://prove2.me/theorems/8a9a6cde-9d5b-509a-a47a-65c9532da064
-- title:
--   Segment: nodup ms
-- statement:
--   The Segment construction uses the nodup ms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapIntertwiningMapBijectiveOfIsSmooth.lean#L210-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapIntertwiningMapBijectiveOfIsSmooth.lean#L210-L210

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_54.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentResolvent
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Polynomial Cardinal
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Segment
open GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.Segment.nodup_ms (Δ : Segment k) : Δ.ms.Nodup := by sorry
