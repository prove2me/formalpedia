-- Prove2me | Theorems.hex_8a.hex_24.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_padExp_apply
-- name    : PositivityTheory.Xgp.c_bm_exists_boundary.padExp_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:24:01.055979+00:00
-- url     : https://prove2.me/theorems/8a24118f-224c-416e-9437-4520dd20dfb7
-- title:
--   c bm exists boundary: pad Exp apply
-- statement:
--   The c bm exists boundary construction uses the pad Exp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/BlkDegLeTotalDegree.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/BlkDegLeTotalDegree.lean#L38-L53

import Mathlib
import Definitions.hex_a7.hex_68.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemConePtsIffChartIdeal
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_da.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsIntersectionFamily
import Definitions.hex_95.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlkDegLeTotalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Classical
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.Xgp.c_bm_exists_boundary.padExp_apply (p : (k : K) → ι k) (T : ℕ) (m : (Σ k, ι k) →₀ ℕ) (k : K) (i : ι k) :
    padExp p T m ⟨k, i⟩ = if i = p k then T - blkDeg m k else 0 := by sorry
