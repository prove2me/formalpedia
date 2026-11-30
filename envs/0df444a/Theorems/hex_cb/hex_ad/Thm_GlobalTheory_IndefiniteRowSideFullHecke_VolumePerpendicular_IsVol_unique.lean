-- Prove2me | Theorems.hex_cb.hex_ad.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VolumePerpendicular_IsVol_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular.IsVol.unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:12:38.68991+00:00
-- url     : https://prove2.me/theorems/cbad595c-ea2a-5590-a31c-7ab4dcf9887b
-- title:
--   Is Vol: unique
-- statement:
--   The Is Vol construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/VolumePerpendicular.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/VolumePerpendicular.lean#L49-L56

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_VolumePerpendicular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular.IsVol.unique (D : D7) : letI := D.host.cmStar;
    ∀ (W : HSpace D.host.E) (P Q : ℕ) (V V' : ℝ), IsVol D W P Q V → IsVol D W P Q V' → V = V' := by sorry
