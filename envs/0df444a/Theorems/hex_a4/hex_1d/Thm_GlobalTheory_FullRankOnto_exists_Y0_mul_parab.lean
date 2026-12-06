-- Prove2me | Theorems.hex_a4.hex_1d.Thm_GlobalTheory_FullRankOnto_exists_Y0_mul_parab
-- name    : GlobalTheory.FullRankOnto.exists_Y0_mul_parab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:15:08.523796+00:00
-- url     : https://prove2.me/theorems/a41deef3-8d47-567e-9a5a-0d0cdc666e4d
-- title:
--   Full Rank Onto: exists Y0 mul parab
-- statement:
--   The Full Rank Onto construction uses the exists Y0 mul parab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaSurjective.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaSurjective.lean#L106-L119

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

theorem GlobalTheory.FullRankOnto.exists_Y0_mul_parab (hnd : n ≤ d) {p : GL (Fin d) k}
    (hp : p ∈ GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic.stdMaxParab k (Nat.sub_add_cancel hnd)) :
    ∃ D : GL (Fin n) k, Yo * p.val = D.val * Yo := by sorry
