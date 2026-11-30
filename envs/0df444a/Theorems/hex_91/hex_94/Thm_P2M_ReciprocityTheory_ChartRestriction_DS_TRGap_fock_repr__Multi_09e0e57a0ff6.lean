-- Prove2me | Theorems.hex_91.hex_94.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_fock_repr__Multi_09e0e57a0ff6
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_fock_repr__Multi_09e0e57a0ff6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:41.108225+00:00
-- url     : https://prove2.me/theorems/91943d43-c2f2-53ae-a201-905a648d3568
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap fock repr  Multi 09e0e57a0ff6: P2 M Reciprocity Theory Chart Restriction DS TRGap fock repr  Multi 09e0e57a0ff6
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap fock repr  Multi 09e0e57a0ff6 construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap fock repr  Multi 09e0e57a0ff6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DetOneSubEqSumMinors.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DetOneSubEqSumMinors.lean#L30-L40

import Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Definitions.hex_3f.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DetOneSubEqSumMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_fock_repr__Multi_09e0e57a0ff6 (S : Finset (Fin (n * n))) (v : Fin S.card → (Fin n × Fin n → ℂ)) :
    (fockBasis n).repr (ExteriorAlgebra.ιMulti ℂ S.card v) S =
      (Matrix.of fun i j => v i (finProdFinEquiv.symm (S.orderEmbOfFin rfl j))).det := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«fock_repr_ιMulti» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_fock_repr__Multi_09e0e57a0ff6
