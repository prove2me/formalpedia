-- Prove2me | Theorems.hex_83.hex_bc.Thm_GlobalTheory_UnramExt_isDomain_of_maximalIdeal_eq_span
-- name    : GlobalTheory.UnramExt.isDomain_of_maximalIdeal_eq_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:23:08.722078+00:00
-- url     : https://prove2.me/theorems/83bce281-d20d-49cf-9581-1d029a38121f
-- title:
--   Unram Ext: is Domain of maximal Ideal eq span
-- statement:
--   The Unram Ext construction uses the is Domain of maximal Ideal eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrResidueLiftIrreducible.lean#L91-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrResidueLiftIrreducible.lean#L91-L102

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_dd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrResidueLiftIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.LN Polynomial
open GlobalTheory GlobalTheory.UnramExt

theorem GlobalTheory.UnramExt.isDomain_of_maximalIdeal_eq_span {V : Type} [CommRing V] [IsLocalRing V]
    [IsNoetherianRing V] {π : V} (hπ : maximalIdeal V = Ideal.span {π}) (hn : ∀ n : ℕ, π ^ n ≠ 0) :
    IsDomain V := by sorry
