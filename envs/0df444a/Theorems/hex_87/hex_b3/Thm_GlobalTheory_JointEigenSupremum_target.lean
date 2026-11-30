-- Prove2me | Theorems.hex_87.hex_b3.Thm_GlobalTheory_JointEigenSupremum_target
-- name    : GlobalTheory.JointEigenSupremum.target
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:31.406254+00:00
-- url     : https://prove2.me/theorems/87b39d93-7321-4cd9-84b6-f75758df591d
-- title:
--   Joint Eigen Supremum: target
-- statement:
--   The Joint Eigen Supremum construction uses the target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JointEigenMemISup.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JointEigenMemISup.lean#L54-L55

import Mathlib
import Definitions.hex_f0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEigenMemISup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem GlobalTheory.JointEigenSupremum.target : ∀ {ι κ M : Type} [inst : AddCommGroup M] [inst_1 : Module ℂ M] (op : ι → Module.End ℂ M) (χ : κ → ι → ℂ) (E : κ → Submodule ℂ M), (∀ (k : κ), ∀ y ∈ E k, ∀ (i : ι), (op i : M → M) y = χ k i • y) → ∀ (ψ : ι → ℂ) (x : M), x ≠ (0 : M) → (∀ (i : ι), (op i : M → M) x = ψ i • x) → x ∈ ⨆ (k : κ), E k → ∃ (k : κ), χ k = ψ := by sorry
