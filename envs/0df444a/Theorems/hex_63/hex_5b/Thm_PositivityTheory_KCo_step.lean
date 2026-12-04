-- Prove2me | Theorems.hex_63.hex_5b.Thm_PositivityTheory_KCo_step
-- name    : PositivityTheory.KCo.step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:02:26.006055+00:00
-- url     : https://prove2.me/theorems/635b433b-f24a-57af-a8c1-eeac6313a149
-- title:
--   KCo: step
-- statement:
--   The KCo construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L236-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L236-L315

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

theorem PositivityTheory.KCo.step (hi : i ∉ S) {ν α : kˣ →* ℂˣ} (hν : USm ν) (h1 : ν ≠ 1) {Φ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΦ : Φ ∈ SB (Matrix (Fin n) (Fin d) k)) (h0 : ∀ Y : Matrix (Fin n) (Fin d) k, ¬ LinearIndepOn k Y S → Φ Y = 0) :
    ∃ Ψ ∈ SB (Matrix (Fin n) (Fin d) k), (∀ Y : Matrix (Fin n) (Fin d) k, ¬ LinearIndepOn k Y (insert i S : Finset _) → Ψ Y = 0) ∧ Φ - Ψ ∈ aug n d ν α := by sorry
