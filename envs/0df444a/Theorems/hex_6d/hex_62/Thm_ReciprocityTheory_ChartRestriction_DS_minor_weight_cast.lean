-- Prove2me | Theorems.hex_6d.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_minor_weight_cast
-- name    : ReciprocityTheory.ChartRestriction.DS.minor_weight_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:29.817051+00:00
-- url     : https://prove2.me/theorems/6d62a019-c1e2-57b4-ba90-8ed571f6dcbd
-- title:
--   DS: minor weight cast
-- statement:
--   The DS construction uses the minor weight cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/EigenvectorUnitaryMulStar.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/EigenvectorUnitaryMulStar.lean#L23-L30

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ea.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LeadingMinorConjDiagonal
import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.minor_weight_cast {ε : Fin n → Bool} (z : PCoord ε → ℂ) {i : ℕ} (hi : i ≤ n)
    (S : {S : Finset (Fin n) // S.card = i}) :
    ((wS z hi S : ℝ) : ℂ) =
      (((pmat_isHermitian z).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hi)
        (S.1.orderEmbOfFin S.2)).det *
      star (((pmat_isHermitian z).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hi)
        (S.1.orderEmbOfFin S.2)).det := by sorry
