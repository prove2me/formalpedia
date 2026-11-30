-- Prove2me | Theorems.hex_7d.hex_2d.Thm_GlobalTheory_DepthRadii_coeff_Phi
-- name    : GlobalTheory.DepthRadii.coeff_Phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:49:55.105804+00:00
-- url     : https://prove2.me/theorems/7d2db792-24f1-5b74-81c2-a0a1d68162e1
-- title:
--   Depth Radii: coeff Phi
-- statement:
--   The Depth Radii construction uses the coeff Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean#L233-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean#L233-L243

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {d M : ℕ}

theorem GlobalTheory.DepthRadii.coeff_Phi {p : ℕ} {c : Fin d → ℕ → Fin d → C} (hc0 : ∀ a, c a 0 = Pi.single a 1)
    (z t : Fin d → MvPowerSeries (Fin M) C) (b : Fin d) (α : Fin M →₀ ℕ) :
    coeff α (Phi p c z t b) = coeff α (z b) - ∑ n ∈ Finset.range (Finsupp.degree α),
      ∑ a, c a (n + 1) b * coeff α (t a ^ (p ^ (n + 1))) := by sorry
