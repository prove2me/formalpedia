-- Prove2me | Theorems.hex_9b.hex_24.Thm_PositivityTheory_RgUd_Exp_Move2_factor_of_equiv
-- name    : PositivityTheory.RgUd.Exp.Move2.factor_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:48:58.107792+00:00
-- url     : https://prove2.me/theorems/9b246431-03f4-5f30-a02b-2a318f405b58
-- title:
--   Move2: factor of equiv
-- statement:
--   The Move2 construction uses the factor of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/FirstPairExistence/ExistsPairFirst.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/FirstPairExistence/ExistsPairFirst.lean#L17-L23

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

theorem PositivityTheory.RgUd.Exp.Move2.factor_of_equiv (hF : FactorIrr k) {r t : ℕ} {V W U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] {A : Representation ℂ (GL (Fin r) k) V}
    {B : Representation ℂ (GL (Fin t) k) W} {π : Representation ℂ (GL (Fin (r + t)) k) U}
    (E : Nonempty ((prod₂ A B).Equiv π)) (hπ : π.IsIrreducible) (hA : IsSmooth A) (hB : IsSmooth B) :
    A.IsIrreducible ∧ B.IsIrreducible := by sorry
