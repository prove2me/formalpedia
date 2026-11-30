-- Prove2me | Theorems.hex_d6.hex_05.Thm_GlobalTheory_RestrMeas_iUnion_level
-- name    : GlobalTheory.RestrMeas.iUnion_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:39:29.794215+00:00
-- url     : https://prove2.me/theorems/d605398a-94e4-5902-8870-0ae38c0ae2e8
-- title:
--   Restr Meas: i Union level
-- statement:
--   The Restr Meas construction uses the i Union level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L70-L75

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.RestrMeas
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} {pa : ∀ w, X → Ya w} {pf : ∀ v, X → Yf v}
  {K : ∀ v, Set (Yf v)}

theorem GlobalTheory.RestrMeas.iUnion_level (hX : ∀ x, ∀ᶠ v in cofinite, pf v x ∈ K v) (S₀ : Finset V) :
    ⋃ S : {S : Finset V // S₀ ⊆ S}, {x | ∀ v ∉ S.1, pf v x ∈ K v} = univ := by sorry
