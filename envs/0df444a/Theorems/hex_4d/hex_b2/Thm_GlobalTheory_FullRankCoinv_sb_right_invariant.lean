-- Prove2me | Theorems.hex_4d.hex_b2.Thm_GlobalTheory_FullRankCoinv_sb_right_invariant
-- name    : GlobalTheory.FullRankCoinv.sb_right_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:43:32.257244+00:00
-- url     : https://prove2.me/theorems/4db295d4-01d1-5a97-9ab3-fd899d9cd2af
-- title:
--   Full Rank Coinv: sb right invariant
-- statement:
--   The Full Rank Coinv construction uses the sb right invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankCoinvariantInducedIso.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankCoinvariantInducedIso.lean#L15-L37

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_b8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZetaStatement
import Definitions.hex_71.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjectiveStatement
import Definitions.hex_35.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaKernelStatement
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip
open scoped Topology Matrix
open GlobalTheory GlobalTheory.FullRankCoinv

theorem GlobalTheory.FullRankCoinv.sb_right_invariant : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (Ψ : Matrix (Fin n) (Fin d) k → ℂ), Ψ ∈ GlobalTheory.WeilM.SB (Matrix (Fin n) (Fin d) k) →
    ∃ U ∈ nhds (1 : GL (Fin d) k), ∀ u ∈ U, ∀ X : Matrix (Fin n) (Fin d) k, Ψ (X * u.val) = Ψ X := by sorry
