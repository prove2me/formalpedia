-- Prove2me | Theorems.hex_a1.hex_1e.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_contr_of_ne
-- name    : GlobalTheory.TorsionForm.FlatAcyc.wedge_contr_of_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:33:52.358809+00:00
-- url     : https://prove2.me/theorems/a11e56bb-779e-40cb-828a-11803589688a
-- title:
--   Flat Acyc: wedge contr of ne
-- statement:
--   The Flat Acyc construction uses the wedge contr of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L77-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L77-L92

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.wedge_contr_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) (w : Ext m) :
    wedge i (contr j w) = -contr j (wedge i w) := by sorry
