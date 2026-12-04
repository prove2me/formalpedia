-- Prove2me | Theorems.hex_c1.hex_43.Thm_GlobalTheory_NormalCore_UnipMove_tv_mul_add
-- name    : GlobalTheory.NormalCore.UnipMove.tv_mul_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:56:09.697972+00:00
-- url     : https://prove2.me/theorems/c1437df4-3236-5ad9-a221-479305124bdc
-- title:
--   Unip Move: tv mul add
-- statement:
--   The Unip Move construction uses the tv mul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L119-L124

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
import Theorems.hex_ca.hex_4d.Thm_GlobalTheory_OddRank_row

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

theorem GlobalTheory.NormalCore.UnipMove.tv_mul_add {m l : ℕ} (P : Matrix (Fin m) (Fin l) k) (c : Fin m → k) (e : Fin l → k) (i₀ : Fin m)
    (hc0 : c i₀ = 0) (hrow : P.row i₀ = e) : (1 + vecMulVec (-c) (Pi.single i₀ 1)) * (P + vecMulVec c e) = P := by sorry
