-- Prove2me | Theorems.hex_94.hex_ac.Thm_DiscreteGroups_sglob_DzType_Rt_pinned_of_green_le
-- name    : DiscreteGroups.sglob.DzType.Rt.pinned_of_green_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:43:10.239408+00:00
-- url     : https://prove2.me/theorems/94acf9a0-0a41-520a-a94c-919057881a83
-- title:
--   Rt: pinned of green le
-- statement:
--   The Rt construction uses the pinned of green le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/IneEqOfHasGreenLe.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/IneEqOfHasGreenLe.lean#L66-L77

import Mathlib
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_f1.hex_2b.Def_Development_DiscreteGroups_GlobalIrreducibility_IneEqOfHasGreenLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open Polynomial GlobalTheory GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.SerSys.TameGen CategoryTheory
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem DiscreteGroups.sglob.DzType.Rt.pinned_of_green_le (b : ℕ) (S : Sys g) (L : LabelDatum g) {LP : Type} (ine : LP → ℂ[X]) (rec : GLRep g → LP)
    (hG : Green) (hT : TameParamLe b L ine rec) (hS : LabelsCusp S L) : PinnedLe b S L.teich ine rec := by sorry
