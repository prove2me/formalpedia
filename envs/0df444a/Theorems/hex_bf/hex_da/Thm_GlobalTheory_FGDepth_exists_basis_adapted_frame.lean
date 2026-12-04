-- Prove2me | Theorems.hex_bf.hex_da.Thm_GlobalTheory_FGDepth_exists_basis_adapted_frame
-- name    : GlobalTheory.FGDepth.exists_basis_adapted_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:38:30.958903+00:00
-- url     : https://prove2.me/theorems/bfda9dd7-6604-467b-b853-9cf223d37506
-- title:
--   FGDepth: exists basis adapted frame
-- statement:
--   The FGDepth construction uses the exists basis adapted frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTypicalCurveBasisAdaptedToSaturatedFrame.lean#L45-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTypicalCurveBasisAdaptedToSaturatedFrame.lean#L45-L142

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_55.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTypicalCurveBasisAdaptedToSaturatedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth

theorem GlobalTheory.FGDepth.exists_basis_adapted_frame : ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : AddValuation C (WithTop ℝ)) (p : ℕ), p.Prime → v (p : C) = 1 → ∀ (d h : ℕ), 0 < h →
    ∀ (ty : Fin d → ZMod h) (G : LogFGL v d), MuAction G p h ty → ∀ (τ : ZMod h) (j i : ℕ),
    (Finset.univ.filter fun a => ty a = τ + 1).card ≤ j → ∀ u : Fin i → Fin d → C,
    IsSatFrame v u → (∀ a e, ty e ≠ τ → u a e = 0) →
    ∃ (γ : Fin d → Fin d → PowerSeries C) (r : Fin i ↪ Fin d) (g : Matrix (Fin i) (Fin i) C),
      IsBasis G p ty γ ∧ (∀ a b, IsIntV v (g a b)) ∧ v g.det = 0 ∧
      (∀ a, tangent (γ (r a)) = ∑ a', g a a' • u a') ∧
      ∀ a : Fin i, j ≤ a.val → G.lc p (γ (r a)) 1 = 0 := by sorry
