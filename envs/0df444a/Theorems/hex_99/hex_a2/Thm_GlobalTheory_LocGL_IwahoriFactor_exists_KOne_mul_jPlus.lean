-- Prove2me | Theorems.hex_99.hex_a2.Thm_GlobalTheory_LocGL_IwahoriFactor_exists_KOne_mul_jPlus
-- name    : GlobalTheory.LocGL.IwahoriFactor.exists_KOne_mul_jPlus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:57:59.015659+00:00
-- url     : https://prove2.me/theorems/99a24cef-43c6-550c-b8e4-d6047155c143
-- title:
--   Iwahori Factor: exists KOne mul j Plus
-- statement:
--   The Iwahori Factor construction uses the exists KOne mul j Plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsJLeviMulJPlus.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsJLeviMulJPlus.lean#L54-L57

import Mathlib
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.IwahoriFactor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]

theorem GlobalTheory.LocGL.IwahoriFactor.exists_KOne_mul_jPlus (e : (Σ a, m a) ≃ n) {g : GL n k} (hg : g ∈ proRad k e) :
    ∃ x ∈ KOne k n, ∃ u ∈ jPlus k e, g = x * u := by sorry
