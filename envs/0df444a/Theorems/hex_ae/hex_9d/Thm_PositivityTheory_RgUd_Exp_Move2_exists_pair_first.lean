-- Prove2me | Theorems.hex_ae.hex_9d.Thm_PositivityTheory_RgUd_Exp_Move2_exists_pair_first
-- name    : PositivityTheory.RgUd.Exp.Move2.exists_pair_first
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:48:31.720903+00:00
-- url     : https://prove2.me/theorems/ae9d9b31-9af5-5ded-811c-a09569b253d6
-- title:
--   Move2: exists pair first
-- statement:
--   The Move2 construction uses the exists pair first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/FirstPairExistence/ExistsPairFirst.lean#L199-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/FirstPairExistence/ExistsPairFirst.lean#L199-L210

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_6c.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_FirstPairExistence_ExistsPairFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Move2
open PositivityTheory.RgUd.Exp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1600000

theorem PositivityTheory.RgUd.Exp.Move2.exists_pair_first (x₀ : IrrGL k) {M : ℕ} {V W U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] (A : Representation ℂ (GL (Fin x₀.1) k) V)
    (B : Representation ℂ (GL (Fin M) k) W) (π : Representation ℂ (GL (Fin (x₀.1 + M)) k) U)
    (hBs : IsSmooth B) (hBi : B.IsIrreducible) (E : Nonempty ((prod₂ A B).Equiv π))
    (EA : Nonempty (x₀.rep.Equiv A)) :
    ∃ (y : IrrGL k) (hd2 : ∑ a, (![x₀, y] a).1 = x₀.1 + M), Nonempty (π.Equiv (prodIrr ![x₀, y] hd2)) := by sorry
