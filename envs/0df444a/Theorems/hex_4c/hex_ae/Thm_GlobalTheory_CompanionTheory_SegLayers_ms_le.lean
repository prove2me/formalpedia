-- Prove2me | Theorems.hex_4c.hex_ae.Thm_GlobalTheory_CompanionTheory_SegLayers_ms_le
-- name    : GlobalTheory.CompanionTheory.SegLayers.ms_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:35.381792+00:00
-- url     : https://prove2.me/theorems/4cae3742-76cf-5ad3-86e5-1ff1539d5be4
-- title:
--   Seg Layers: ms le
-- statement:
--   The Seg Layers construction uses the ms le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedLayersHold.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedLayersHold.lean#L23-L24

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_49.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedLayersHold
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

theorem GlobalTheory.CompanionTheory.SegLayers.ms_le {Δ : Segment k} {s : Multiset (IrrGL k)} (h : ∀ x ∈ Δ.carrier, x ∈ s) : Δ.ms ≤ s := by sorry
