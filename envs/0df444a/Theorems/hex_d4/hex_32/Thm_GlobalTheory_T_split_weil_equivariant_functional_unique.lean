-- Prove2me | Theorems.hex_d4.hex_32.Thm_GlobalTheory_T_split_weil_equivariant_functional_unique
-- name    : GlobalTheory.T.split_weil_equivariant_functional_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:35:49.60646+00:00
-- url     : https://prove2.me/theorems/d4326aed-74f0-5449-934d-a748af4de681
-- title:
--   T: split weil equivariant functional unique
-- statement:
--   The T construction uses the split weil equivariant functional unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUniqueStatement.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUniqueStatement.lean#L8-L18

import Mathlib
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.split_weil_equivariant_functional_unique : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), GlobalTheory.DetEqv.VanishAt k n → ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ), n < m →
    ∀ μ : kˣ →* ℂˣ, (∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) → ∀ L : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k) →ₗ[ℂ] ℂ,
      (∀ (g : GL (Fin (m + 1)) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k)),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k),
          (Φ' : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X) =
            (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X * (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k))) →
        L Φ' = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * L Φ) →
      ∀ Φ : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k), X 0 0 = 0 → (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X) = 0) →
        L Φ = 0 := by sorry
