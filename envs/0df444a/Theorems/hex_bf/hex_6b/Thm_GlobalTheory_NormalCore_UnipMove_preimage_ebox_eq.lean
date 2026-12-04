-- Prove2me | Theorems.hex_bf.hex_6b.Thm_GlobalTheory_NormalCore_UnipMove_preimage_ebox_eq
-- name    : GlobalTheory.NormalCore.UnipMove.preimage_ebox_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:57:02.76725+00:00
-- url     : https://prove2.me/theorems/bf6b1acb-0f78-5213-9186-cd9e7afe6b11
-- title:
--   Unip Move: preimage ebox eq
-- statement:
--   The Unip Move construction uses the preimage ebox eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L90-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L90-L109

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

theorem GlobalTheory.NormalCore.UnipMove.preimage_ebox_eq {m l : ℕ} {ϖ : kˣ} {r : Fin m → Fin l → ℕ} {A A' : Matrix (Fin m) (Fin m) k}
    {B B' : Matrix (Fin l) (Fin l) k} {p q x : Matrix (Fin m) (Fin l) k} (hA : A' * A = 1) (hB : B * B' = 1)
    (hpres : ∀ δ ∈ ebox ϖ 0 r, A * δ * B ∈ ebox ϖ 0 r) (hpres' : ∀ δ ∈ ebox ϖ 0 r, A' * δ * B' ∈ ebox ϖ 0 r)
    (hq : A * q * B = p) (hxq : x - q ∈ ebox ϖ 0 r) : {Y | A * Y * B ∈ ebox ϖ p r} = ebox ϖ x r := by sorry
