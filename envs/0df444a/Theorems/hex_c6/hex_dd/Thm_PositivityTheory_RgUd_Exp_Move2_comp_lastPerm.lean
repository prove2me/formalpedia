-- Prove2me | Theorems.hex_c6.hex_dd.Thm_PositivityTheory_RgUd_Exp_Move2_comp_lastPerm
-- name    : PositivityTheory.RgUd.Exp.Move2.comp_lastPerm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:48:30.798099+00:00
-- url     : https://prove2.me/theorems/c6dde7d1-8a39-58b0-812a-86fa879eb906
-- title:
--   Move2: comp last Perm
-- statement:
--   The Move2 construction uses the comp last Perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/FirstPairExistence/ExistsPairFirst.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/FirstPairExistence/ExistsPairFirst.lean#L162-L173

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

theorem PositivityTheory.RgUd.Exp.Move2.comp_lastPerm {r : ℕ} {α : Type*} (x : Fin (r + 1) → α) (j : Fin (r + 1)) :
    x ∘ lastPerm j = Fin.append (x ∘ j.succAbove) (fun _ : Fin 1 => x j) := by sorry
