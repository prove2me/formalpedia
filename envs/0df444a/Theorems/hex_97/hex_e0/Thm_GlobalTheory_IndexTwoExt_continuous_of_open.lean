-- Prove2me | Theorems.hex_97.hex_e0.Thm_GlobalTheory_IndexTwoExt_continuous_of_open
-- name    : GlobalTheory.IndexTwoExt.continuous_of_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:10:30.07802+00:00
-- url     : https://prove2.me/theorems/97e0e9e5-d306-4c7c-ab70-2d6ed7587d86
-- title:
--   Index Two Ext: continuous of open
-- statement:
--   The Index Two Ext construction uses the continuous of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsExtensionRepIndexTwoOfTraceInvariant.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsExtensionRepIndexTwoOfTraceInvariant.lean#L95-L104

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IndexTwoExt
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

theorem GlobalTheory.IndexTwoExt.continuous_of_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] (H : Subgroup Γ) (hH : IsOpen (H : Set Γ))
    (ρ : Γ →* G) (r : H →* G) (hr : Continuous r) (h : ∀ x : H, ρ x = r x) : Continuous ρ := by sorry
