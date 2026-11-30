-- Prove2me | Theorems.hex_c1.hex_3a.Thm_GlobalTheory_CompanionTheory_SegLayers_not_linked_of_longest
-- name    : GlobalTheory.CompanionTheory.SegLayers.not_linked_of_longest
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:52:47.431143+00:00
-- url     : https://prove2.me/theorems/c13a793f-1aa7-5fde-ab0b-c005a29b6179
-- title:
--   Seg Layers: not linked of longest
-- statement:
--   The Seg Layers construction uses the not linked of longest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedLayersHold.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedLayersHold.lean#L43-L55

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_49.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedLayersHold
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.SegLayers.not_linked_of_longest {s : Multiset (IrrGL k)} {Γ D : Segment k} (hΓ : ∀ x ∈ Γ.carrier, x ∈ s)
    (hm : ∀ D : Segment k, (∀ x ∈ D.carrier, x ∈ s) → D.len ≤ Γ.len) (hD : ∀ x ∈ D.carrier, x ∈ s) :
    ¬ Γ.Linked D := by sorry
