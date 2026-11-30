-- Prove2me | Theorems.hex_77.hex_28.Thm_GlobalTheory_SeriesCompare_exists_match
-- name    : GlobalTheory.SeriesCompare.exists_match
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:51:40.888446+00:00
-- url     : https://prove2.me/theorems/7728df5d-02dd-53c6-ab38-990cd6cf1018
-- title:
--   Series Compare: exists match
-- statement:
--   The Series Compare construction uses the exists match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L164-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L164-L199

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ}

theorem GlobalTheory.SeriesCompare.exists_match (hio : Function.Injective N.io) (hio' : Function.Injective N'.io) (hn : n ≠ 0)
    (hd : ∀ (j : ℕ) (g : N.Gt), ∃ g' : N.Gt, g' ^ n ^ j = g)
    (hc : ∀ j (p p' : N'.QT ((n ^ j) ^ 2)), N'.QEq p p' → N'.tx (n ^ j) p' = N'.tx (n ^ j) p)
    (w : TowerIso N N' n) {c₀ : C} (h0 : c₀ ≠ 0) (hw : w.Proportional c₀) :
    ∃ mt : Match N N' n, mt.c₀ = c₀ ∧ SameMatch mt w := by sorry
