-- Prove2me | Theorems.hex_cb.hex_b5.Thm_GlobalTheory_KFinSep_kfin_entry
-- name    : GlobalTheory.KFinSep.kfin_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:06:05.944154+00:00
-- url     : https://prove2.me/theorems/cbb5910d-b11b-57a7-91c1-a14096a63f7f
-- title:
--   KFin Sep: kfin entry
-- statement:
--   The KFin Sep construction uses the kfin entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfOrthKfin.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfOrthKfin.lean#L67-L73

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfOrthKfin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinSep
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.KFinSep.kfin_entry (i j : Fin n) : KFinFun ε (fun k => toMK k i j) := by sorry
