-- Prove2me | Theorems.hex_96.hex_58.Thm_GlobalTheory_PolFan_exists_enum_fin
-- name    : GlobalTheory.PolFan.exists_enum_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:08:46.67797+00:00
-- url     : https://prove2.me/theorems/96588890-b110-570b-a49f-4b489b504e7a
-- title:
--   Pol Fan: exists enum fin
-- statement:
--   The Pol Fan construction uses the exists enum fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionBarycentreCellNextStage.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionBarycentreCellNextStage.lean#L12-L19

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_45.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.exists_enum_fin {n : ℕ} (P : Fin n → Prop) :
    ∃ (p : ℕ) (e : Fin p ↪ Fin n), ∀ k, P k ↔ k ∈ Set.range e := by sorry
