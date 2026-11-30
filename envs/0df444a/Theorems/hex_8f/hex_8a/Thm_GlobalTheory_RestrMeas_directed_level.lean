-- Prove2me | Theorems.hex_8f.hex_8a.Thm_GlobalTheory_RestrMeas_directed_level
-- name    : GlobalTheory.RestrMeas.directed_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:39:25.895296+00:00
-- url     : https://prove2.me/theorems/8f8a5600-bb73-5065-81be-bc4172a9c99d
-- title:
--   Restr Meas: directed level
-- statement:
--   The Restr Meas construction uses the directed level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L77-L81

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

theorem GlobalTheory.RestrMeas.directed_level (S₀ : Finset V) :
    Directed (· ⊆ ·) fun S : {S : Finset V // S₀ ⊆ S} => {x | ∀ v ∉ S.1, pf v x ∈ K v} := by sorry
