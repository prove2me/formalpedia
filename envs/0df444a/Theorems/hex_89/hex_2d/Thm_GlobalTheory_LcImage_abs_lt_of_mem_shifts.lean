-- Prove2me | Theorems.hex_89.hex_2d.Thm_GlobalTheory_LcImage_abs_lt_of_mem_shifts
-- name    : GlobalTheory.LcImage.abs_lt_of_mem_shifts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:58:00.569193+00:00
-- url     : https://prove2.me/theorems/892d4eaf-1377-5b69-8441-35090ad81898
-- title:
--   Lc Image: abs lt of mem shifts
-- statement:
--   The Lc Image construction uses the abs lt of mem shifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentMonodromyImageValuation.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentMonodromyImageValuation.lean#L17-L21

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMapOfAevalMulEqZero
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvaluesStatement
import Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentOperatorPreservesLatticeStatement
import Definitions.hex_0c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcImage
open GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction

theorem GlobalTheory.LcImage.abs_lt_of_mem_shifts {l : ℕ} {U : Finset ℤ} {η H : ℕ} (hU : U ⊆ Finset.Icc (-(η : ℤ)) H)
    (hl : H + η < l) {n : ℤ} (hn : n ∈ shifts U η) : |n| < l := by sorry
