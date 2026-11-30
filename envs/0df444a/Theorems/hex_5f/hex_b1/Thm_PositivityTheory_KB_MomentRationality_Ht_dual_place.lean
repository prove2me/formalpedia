-- Prove2me | Theorems.hex_5f.hex_b1.Thm_PositivityTheory_KB_MomentRationality_Ht_dual_place
-- name    : PositivityTheory.KB.MomentRationality.Ht.dual_place
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:38.422104+00:00
-- url     : https://prove2.me/theorems/5fb1e877-d165-5e0f-a0fa-c3da733e0d0f
-- title:
--   Ht: dual place
-- statement:
--   The Ht construction uses the dual place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/PrimalPlace.lean#L70-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/PrimalPlace.lean#L70-L108

import Definitions.hex_7c.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SumSqGe
import Definitions.hex_92.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_PrimalPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.Ht.dual_place {g : GL (Fin N) L} {z : InfinitePlace L → ℂ} {c : Sp L N}
    (hc : ∀ w, mt c w = z w • (g : Matrix (Fin N) (Fin N) L).map w.embedding)
    {M : ℝ} {p : Sp L N} (hp : p ∈ Om L N M) {s : Fin N → ℝ} (hs : ∑ i, s i = 0) {k : Sp L N} (hk : k ∈ KS L N)
    (y : Lat L N) {i1 : Fin N} (hlt : ∀ j, j < i1 → ((g : Matrix (Fin N) (Fin N) L)ᵀ *ᵥ toL y) j = 0)
    (w : InfinitePlace L) :
    (Real.exp (s i1) * M⁻¹ * (‖z w‖ * ‖w.embedding (((g : Matrix (Fin N) (Fin N) L)ᵀ *ᵥ toL y) i1)‖)) ^ 2 ≤
      ∑ i, ‖((mt (c * (p * dg L N s hs * k)) w)ᵀ *ᵥ toR y w) i‖ ^ 2 := by sorry
