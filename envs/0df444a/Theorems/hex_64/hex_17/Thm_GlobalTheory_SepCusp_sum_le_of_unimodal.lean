-- Prove2me | Theorems.hex_64.hex_17.Thm_GlobalTheory_SepCusp_sum_le_of_unimodal
-- name    : GlobalTheory.SepCusp.sum_le_of_unimodal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:51:40.220418+00:00
-- url     : https://prove2.me/theorems/64176d26-288a-5b32-b687-04f4301af244
-- title:
--   Sep Cusp: sum le of unimodal
-- statement:
--   The Sep Cusp construction uses the sum le of unimodal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSectionInSpanOfGap.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSectionInSpanOfGap.lean#L27-L43

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_8e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.GramDeterminantReal ReciprocityTheory.ChartRestriction.G.FD.PositiveMinorUnits
  ReciprocityTheory.ChartRestriction.G.FD.MajorantFamilyNorms ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FactorialDivisibilityBounds
noncomputable section
open GlobalTheory GlobalTheory.SepCusp

theorem GlobalTheory.SepCusp.sum_le_of_unimodal (a L : ℕ → ℝ) (p r : ℕ) (hp : p ≤ r) (M : ℝ) (h0 : L 0 = 0) (hr : L r = 0)
    (hup : ∀ k < p, L k ≤ L (k + 1)) (hdown : ∀ k, p ≤ k → k < r → L (k + 1) ≤ L k)
    (ha : ∀ k < p, a k ≤ M) (hb : ∀ k, p ≤ k → k < r → M + 1 / 2 ≤ a k) :
    ∑ k ∈ Finset.range r, a k * (L (k + 1) - L k) ≤ -(1 / 2) * L p := by sorry
