-- Prove2me | Theorems.hex_70.hex_96.Thm_GlobalTheory_SplitFlip_consBlock_mul_mem
-- name    : GlobalTheory.SplitFlip.consBlock_mul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:21:59.063486+00:00
-- url     : https://prove2.me/theorems/7096d790-0e06-53d7-b073-c9e19e9a654e
-- title:
--   Split Flip: cons Block mul mem
-- statement:
--   The Split Flip construction uses the cons Block mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L156-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L156-L163

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
variable {n : ℕ}

theorem GlobalTheory.SplitFlip.consBlock_mul_mem {Λ : Submodule 𝒪[k] (D → k)} (u : k) (c : Fin n → k) (γ : Matrix (Fin n) (Fin n) k)
    (Y : Matrix (Fin (n + 1)) D k) : consBlock u c γ * Y ∈ matLat _ Λ ↔
      γ * Y.submatrix Fin.succ id ∈ matLat _ Λ ∧ u • Y.row 0 + c ᵥ* Y.submatrix Fin.succ id ∈ Λ := by sorry
