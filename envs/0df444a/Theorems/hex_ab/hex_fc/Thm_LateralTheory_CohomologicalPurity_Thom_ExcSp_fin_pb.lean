-- Prove2me | Theorems.hex_ab.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_fin_pb
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.fin_pb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:07:51.865265+00:00
-- url     : https://prove2.me/theorems/abfca011-625e-57ba-b3b8-92494c195ddf
-- title:
--   Exc Sp: fin pb
-- statement:
--   The Exc Sp construction uses the fin pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/IsPullbackOfApp.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/IsPullbackOfApp.lean#L8-L29

import Definitions.hex_55.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCokIsoPf
import Definitions.hex_df.hex_7c.Def_Development_EtaleCohomology_CohomologicalPurity_IsPullbackOfApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.fin_pb {α β γ δ M : Type*} [AddCommMonoid M] (t : α → β) (l : α → γ) (r : β → δ) (b : γ → δ)
    (w : ∀ a, r (t a) = b (l a)) (hpb : ∀ x y, r x = b y → ∃ a, t a = x ∧ l a = y)
    (ht : Function.Injective t) (hr : Function.Injective r) (hb : Function.Injective b)
    (x : β →₀ M) (y : γ →₀ M) (h : Finsupp.mapDomain r x = Finsupp.mapDomain b y) :
    ∃ z : α →₀ M, Finsupp.mapDomain t z = x ∧ Finsupp.mapDomain l z = y := by sorry
