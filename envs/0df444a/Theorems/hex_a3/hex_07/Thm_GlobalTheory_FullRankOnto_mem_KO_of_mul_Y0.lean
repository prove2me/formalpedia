-- Prove2me | Theorems.hex_a3.hex_07.Thm_GlobalTheory_FullRankOnto_mem_KO_of_mul_Y0
-- name    : GlobalTheory.FullRankOnto.mem_KO_of_mul_Y0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:17:07.648629+00:00
-- url     : https://prove2.me/theorems/a307db4c-6925-59d9-9527-cf482ccb4be1
-- title:
--   Full Rank Onto: mem KO of mul Y0
-- statement:
--   The Full Rank Onto construction uses the mem KO of mul Y0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaSurjective.lean#L152-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaSurjective.lean#L152-L163

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
local notation "Yo" => GlobalTheory.FullRankCoinv.Y0 k n d
variable {ν : kˣ →* ℂˣ} {f : GL (Fin d) k → ℂ}

theorem GlobalTheory.FullRankOnto.mem_KO_of_mul_Y0 (hnd : n ≤ d) {g : GL (Fin n) k} {κ₀ κ : GL (Fin d) k} (h₀ : κ₀ ∈ KO k (Fin d))
    (hκ : κ ∈ KO k (Fin d)) (h : g.val * (Yo * κ₀.val) = Yo * κ.val) : g ∈ KO k (Fin n) := by sorry
