-- Prove2me | Theorems.hex_56.hex_cf.Thm_Formalism_MainNotions_BridgeLemma_CData_count_of_steps
-- name    : Formalism.MainNotions.BridgeLemma.CData.count_of_steps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:53:10.062585+00:00
-- url     : https://prove2.me/theorems/56cfca0c-7af3-5cb6-a3b6-15f7cd06b843
-- title:
--   CData: count of steps
-- statement:
--   The CData construction uses the count of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L247-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L247-L332

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
open Classical

theorem Formalism.MainNotions.BridgeLemma.CData.count_of_steps {c₁ A₁ c' : ℝ} {n₁ : ℕ}
    (hFS : ∀ (n f : ℕ) (D Ds pr E₁ E₂ : ℝ), n₁ ≤ n → 1 ≤ f → 0 ≤ D → 0 ≤ Ds → pr ≤ 1 →
      1 - Real.exp (-(c₁ * n * f * Real.log n)) ≤ pr →
      |E₁| ≤ A₁ * Real.exp (-(c₁ * n * f * Real.log n)) * Ds →
      |E₂| ≤ A₁ * Real.exp (-((n : ℝ) ^ 2 * f)) * D →
      D = Ds * pr + E₁ + E₂ → |D - Ds| ≤ Real.exp (-(c' * n * f * Real.log n)) * Ds)
    (hn : n₁ ≤ X.I.n) (hDS : ∀ v, IsDS (X.I.ε v) (X.lam v) (X.σ v)) (hw : ∀ v, ‖X.w v‖ = 1)
    (hp : X.I.IsPosType X.e)
    (hproj : ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T ∧ FiniteDimensional ℂ (X.rg T) ∧
      Module.finrank ℂ (X.rg T) = X.I.Dcount X.σs X.μf X.fund X.R X.Re)
    (hT : X.OpExists) (hK : X.KernelDiag) (hV : X.FinVol) (hR : X.Regions c₁ A₁) : X.ConC c' := by sorry
