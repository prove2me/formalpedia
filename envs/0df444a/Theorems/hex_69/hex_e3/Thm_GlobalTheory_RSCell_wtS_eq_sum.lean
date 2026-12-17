-- Prove2me | Theorems.hex_69.hex_e3.Thm_GlobalTheory_RSCell_wtS_eq_sum
-- name    : GlobalTheory.RSCell.wtS_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:42:32.396565+00:00
-- url     : https://prove2.me/theorems/69e3e87d-9607-5902-b415-e92da9a475e6
-- title:
--   RSCell: wt S eq sum
-- statement:
--   The RSCell construction uses the wt S eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalLocalFactorNormSq.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalLocalFactorNormSq.lean#L13-L21

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_cc.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumPairsEq
import Definitions.hex_86.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalLocalFactorNormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal nonZeroDivisors Classical
open GlobalTheory GlobalTheory.RSCell

theorem GlobalTheory.RSCell.wtS_eq_sum (N : ℕ) (a : Fin N → ℤ) :
    GlobalTheory.CellDec.wtS N a = ∑ i : Fin N, ((N : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) * a i := by sorry
