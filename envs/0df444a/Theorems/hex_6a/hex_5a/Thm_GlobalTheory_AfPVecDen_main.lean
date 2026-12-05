-- Prove2me | Theorems.hex_6a.hex_5a.Thm_GlobalTheory_AfPVecDen_main
-- name    : GlobalTheory.AfPVecDen.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:23:28.133212+00:00
-- url     : https://prove2.me/theorems/6a5a8a68-ebd7-5c24-91aa-2b9b1cbd6110
-- title:
--   Af PVec Den: main
-- statement:
--   The Af PVec Den construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalIdealFrobeniusProduct.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalIdealFrobeniusProduct.lean#L10-L32

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRationalBoundedDenominators
import Definitions.hex_28.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalIdealFrobeniusProduct
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AfPVecDen

theorem GlobalTheory.AfPVecDen.main : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module ℚ V] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ V) (Ω : Set (AfP p ⊗[ℚ] V)),
    @IsCompact _ (moduleTopology (AfP p) (AfP p ⊗[ℚ] V)) Ω →
    ∃ M : ℕ, 0 < M ∧ ∀ c : V, (1 : AfP p) ⊗ₜ[ℚ] c ∈ Ω → ∀ i, ∃ (k : ℤ) (e : ℕ),
      b.repr c i * ((M : ℚ) * (p : ℚ) ^ e) = k := by sorry
