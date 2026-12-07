-- Prove2me | Theorems.hex_d0.hex_9b.Thm_GlobalTheory_BSP_pow_dvd_map_of_smul_eq
-- name    : GlobalTheory.BSP.pow_dvd_map_of_smul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:51:19.667456+00:00
-- url     : https://prove2.me/theorems/d09bd9d5-0652-5d71-aa18-c6ec59139b0a
-- title:
--   BSP: pow dvd map of smul eq
-- statement:
--   The BSP construction uses the pow dvd map of smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowDvdGaloisComparisonMatrix.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowDvdGaloisComparisonMatrix.lean#L15-L40

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_4b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelGaloisComparisonMatrixStatement
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopBasisDiscRegularStatement
import Definitions.hex_e5.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitAndAinfSaturatedStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_b7.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowDvdGaloisComparisonMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.pow_dvd_map_of_smul_eq {A D W : Type} [CommRing A] [CommRing D] [CommRing W] {n : Type} [Fintype n]
    [DecidableEq n] (i : A →+* D) (hi : Function.Injective i) (j : A →+* W) (t t' : A) (N l k : ℕ)
    (M Y y : Matrix n n A) (ε : Matrix n n D) (h : i t ^ N • M.map i = i t' ^ N • (Y.map i * ε))
    (hy : y.map i = (l : D) ^ k • ε) (ht : IsUnit (j t')) (hY : IsUnit (Y.map j)) (a b : n) :
    (l : W) ^ k ∣ j (y a b) := by sorry
