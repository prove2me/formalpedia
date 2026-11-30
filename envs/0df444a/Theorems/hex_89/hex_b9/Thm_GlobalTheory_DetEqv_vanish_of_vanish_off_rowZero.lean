-- Prove2me | Theorems.hex_89.hex_b9.Thm_GlobalTheory_DetEqv_vanish_of_vanish_off_rowZero
-- name    : GlobalTheory.DetEqv.vanish_of_vanish_off_rowZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:47.623522+00:00
-- url     : https://prove2.me/theorems/89b9fa8e-415e-5f89-9da1-5d7fd55bbed4
-- title:
--   Det Eqv: vanish of vanish off row Zero
-- statement:
--   The Det Eqv construction uses the vanish of vanish off row Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionalLargeRankVanish.lean#L49-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionalLargeRankVanish.lean#L49-L141

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ec.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.DetEqv
open RowZero

theorem GlobalTheory.DetEqv.vanish_of_vanish_off_rowZero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), GlobalTheory.DetEqv.VanishAt k n → ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ), n + 1 < m →
    ∀ μ : kˣ →* ℂˣ, (∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) → ∀ L : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin m) k) →ₗ[ℂ] ℂ,
      (∀ (g : GL (Fin m) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin m) k)),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin m) k),
          (Φ' : Y × Matrix (Fin (n + 1)) (Fin m) k → ℂ) (y, X) =
            (Φ : Y × Matrix (Fin (n + 1)) (Fin m) k → ℂ) (y, X * (g : Matrix (Fin m) (Fin m) k))) →
        L Φ' = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * L Φ) →
      (∀ Φ : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin m) k),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin m) k), X 0 = 0 → (Φ : Y × Matrix (Fin (n + 1)) (Fin m) k → ℂ) (y, X) = 0) →
        L Φ = 0) →
      L = 0 := by sorry
