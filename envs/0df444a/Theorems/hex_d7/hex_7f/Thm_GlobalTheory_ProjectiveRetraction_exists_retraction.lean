-- Prove2me | Theorems.hex_d7.hex_7f.Thm_GlobalTheory_ProjectiveRetraction_exists_retraction
-- name    : GlobalTheory.ProjectiveRetraction.exists_retraction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:14:36.261879+00:00
-- url     : https://prove2.me/theorems/d77f9ff7-7543-5b7b-aa4b-2d67026ae413
-- title:
--   Projective Retraction: exists retraction
-- statement:
--   The Projective Retraction construction uses the exists retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRetractionOfProjective.lean#L21-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRetractionOfProjective.lean#L21-L60

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_0d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRetractionOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ProjectiveRetraction
open NumberField

theorem GlobalTheory.ProjectiveRetraction.exists_retraction {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V] (M0 L : Submodule (𝓞 E) V) (hL : L.FG)
    (h : Formalism.MainNotions.S.Lat.IsPrimitiveSub M0 L) :
    ∃ r : L →ₗ[𝓞 E] M0, ∀ x : M0, r ⟨(x : V), h.1 x.2⟩ = x := by sorry
