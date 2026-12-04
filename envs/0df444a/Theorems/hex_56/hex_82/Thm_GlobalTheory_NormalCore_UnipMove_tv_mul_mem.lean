-- Prove2me | Theorems.hex_56.hex_82.Thm_GlobalTheory_NormalCore_UnipMove_tv_mul_mem
-- name    : GlobalTheory.NormalCore.UnipMove.tv_mul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:56:54.550107+00:00
-- url     : https://prove2.me/theorems/56825e79-a165-5853-af74-f6878c490fac
-- title:
--   Unip Move: tv mul mem
-- statement:
--   The Unip Move construction uses the tv mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L72-L78

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.UnipMove.tv_mul_mem {m l : ℕ} {ϖ : kˣ} (hϖ : IsUnif ϖ) {N : ℕ} (hN : 1 ≤ N) {r : Fin m → Fin l → ℕ}
    (hr : ∀ i j, N ≤ r i j ∧ r i j ≤ N + 1) {t : Fin m → k}
    (ht : ∀ i, valuation k (t i) ≤ valuation k ((ϖ ^ N : kˣ) : k)) (i₀ : Fin m) {X : Matrix (Fin m) (Fin l) k}
    (hX : X ∈ ebox ϖ 0 r) : (1 + vecMulVec t (Pi.single i₀ 1)) * X ∈ ebox ϖ 0 r := by sorry
