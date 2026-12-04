-- Prove2me | Theorems.hex_7e.hex_52.Thm_GlobalTheory_KFinSep_kfin_conjEntry
-- name    : GlobalTheory.KFinSep.kfin_conjEntry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:49.613056+00:00
-- url     : https://prove2.me/theorems/7e52c0d0-a1c0-5914-9004-bc8e8fefbb31
-- title:
--   KFin Sep: kfin conj Entry
-- statement:
--   The KFin Sep construction uses the kfin conj Entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfOrthKfin.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfOrthKfin.lean#L75-L81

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

theorem GlobalTheory.KFinSep.kfin_conjEntry (i j : Fin n) : KFinFun ε (fun k => star (toMK k i j)) := by sorry
