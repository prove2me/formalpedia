-- Prove2me | Theorems.hex_58.hex_1c.Thm_GlobalTheory_CompanionTheory_SegLayers_term_injective
-- name    : GlobalTheory.CompanionTheory.SegLayers.term_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:05:10.953237+00:00
-- url     : https://prove2.me/theorems/581ce46e-b7c7-5754-b07f-924f55ad29aa
-- title:
--   Seg Layers: term injective
-- statement:
--   The Seg Layers construction uses the term injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedLayersHold.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedLayersHold.lean#L13-L14

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_49.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedLayersHold
import Theorems.hex_35.hex_56.Thm_GlobalTheory_SmGL_Segment_term_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegLayers
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SegLayers.term_injective (Δ : Segment k) : Function.Injective Δ.term := by sorry
