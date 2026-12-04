-- Prove2me | Theorems.hex_b9.hex_79.Thm_PositivityTheory_KCo_exists_gl
-- name    : PositivityTheory.KCo.exists_gl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:55:44.429418+00:00
-- url     : https://prove2.me/theorems/b979af06-02d7-579b-a104-5b5eda9ecb31
-- title:
--   KCo: exists gl
-- statement:
--   The KCo construction uses the exists gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L138-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L138-L161

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n d : ℕ} (S : Finset (Fin n)) (i : Fin n)
variable {S i}

theorem PositivityTheory.KCo.exists_gl (hi : i ∉ S) (ν α : kˣ →* ℂˣ) (x : kˣ) (a : S → k) : ∃ g : GL (Fin n) k, ∀ Φ : Matrix (Fin n) (Fin d) k → ℂ,
    omB ν α g 1 Φ = ((ν x : ℂ) * apow x ((d : ℂ) / 2)) • fun Y => Φ (mv S i x a Y) := by sorry
