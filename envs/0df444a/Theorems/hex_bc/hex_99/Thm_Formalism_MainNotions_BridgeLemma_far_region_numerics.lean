-- Prove2me | Theorems.hex_bc.hex_99.Thm_Formalism_MainNotions_BridgeLemma_far_region_numerics
-- name    : Formalism.MainNotions.BridgeLemma.far_region_numerics
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:50.901731+00:00
-- url     : https://prove2.me/theorems/bc99cce3-e2c1-53cb-b3aa-03f20023c6fc
-- title:
--   Bridge Lemma: far region numerics
-- statement:
--   The Bridge Lemma construction uses the far region numerics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L734-L778
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L734-L778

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
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)

theorem Formalism.MainNotions.BridgeLemma.far_region_numerics (cε C₁ c₁ A : ℝ) (hcε : 0 < cε) (hcε2 : cε ≤ 1 / 2) (hC₁ : 1 ≤ C₁) (hc₁ : 0 < c₁) (hA : 1 ≤ A) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n q f np : ℕ) (rd g b h : ℝ), 1 ≤ n → 1 ≤ q → q ^ 2 ≤ n → 1 ≤ f → np ≤ f →
      Real.log f ≤ Real.sqrt n → 2 ≤ b → 1 ≤ rd → 1 ≤ g → g ≤ b ^ A →
      C₀ * (n : ℝ) ^ 19 * (f : ℝ) ^ 5 * Real.log (b * rd) ≤ h →
      0 < epsN cε n f ∧ epsN cε n f * Real.sqrt (2 * (q : ℝ)) ≤ 1 ∧ 2 * (n : ℝ) ^ 2 * epsN cε n f ≤ 1 ∧
        32 * (2 * (n : ℝ) ^ 2) ≤ h * epsN cε n f ∧ 16 ≤ h * epsN cε n f ^ 2 ∧
        (3 * Real.sqrt n / (Ydat n f rd g b ^ (-(C₁ * q))) ^ 2) ^ (2 * n ^ 2 * f) * 4 ^ np * (2 * np) *
            Real.exp (-(h * epsN cε n f ^ 2 / 16)) ≤
          Real.exp (-(c₁ * n * f * Real.log n)) := by sorry
