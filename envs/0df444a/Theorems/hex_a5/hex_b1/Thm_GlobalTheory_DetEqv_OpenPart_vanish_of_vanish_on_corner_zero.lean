-- Prove2me | Theorems.hex_a5.hex_b1.Thm_GlobalTheory_DetEqv_OpenPart_vanish_of_vanish_on_corner_zero
-- name    : GlobalTheory.DetEqv.OpenPart.vanish_of_vanish_on_corner_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:29:13.380813+00:00
-- url     : https://prove2.me/theorems/a5b11909-1dbc-5a13-aca6-f39b9a2979ce
-- title:
--   Open Part: vanish of vanish on corner zero
-- statement:
--   The Open Part construction uses the vanish of vanish on corner zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUnique.lean#L325-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUnique.lean#L325-L369

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel

theorem GlobalTheory.DetEqv.OpenPart.vanish_of_vanish_on_corner_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), GlobalTheory.DetEqv.VanishAt k n → ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ), n < m →
    ∀ μ : kˣ →* ℂˣ, (∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) → ∀ L : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k) →ₗ[ℂ] ℂ,
      (∀ (g : GL (Fin (m + 1)) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k)),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k),
          (Φ' : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X) =
            (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X * (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k))) →
        L Φ' = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * L Φ) →
      ∀ Φ : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k), X 0 0 = 0 → (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X) = 0) →
        L Φ = 0 := by sorry
