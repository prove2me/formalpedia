-- Prove2me | Theorems.hex_5b.hex_d6.Thm_PositivityTheory_ThKG_Std_ext_mid
-- name    : PositivityTheory.ThKG.Std.ext_mid
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:05:10.900144+00:00
-- url     : https://prove2.me/theorems/5bd6afb6-541b-4c67-a368-f66127fbc6e7
-- title:
--   Std: ext mid
-- statement:
--   The Std construction uses the ext mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/SplitProd.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/SplitProd.lean#L59-L61

import Definitions.hex_c2.hex_8b.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_IntIndPow
import Definitions.hex_59.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_SplitProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix MeasureTheory ValuativeRel Topology GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n d n₁ d₁ : ℕ} {ν : kˣ →* ℂˣ} {ϖ : kˣ} {c : ℕ}
variable {jr : Fin n₁ → Fin n} {jc : Fin d₁ → Fin d}

theorem PositivityTheory.ThKG.Std.ext_mid (hr : Function.Injective jr) (hc : Function.Injective jc) (y : Matrix (Fin n₁) (Fin d₁) k) (i j) :
    ext jr jc y (jr i) (jc j) = y i j := by sorry
