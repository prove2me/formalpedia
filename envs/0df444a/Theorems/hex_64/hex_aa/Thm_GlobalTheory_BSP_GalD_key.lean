-- Prove2me | Theorems.hex_64.hex_aa.Thm_GlobalTheory_BSP_GalD_key
-- name    : GlobalTheory.BSP.GalD.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:48:31.312109+00:00
-- url     : https://prove2.me/theorems/64aa0039-edfa-540b-a5d6-091a88f351fa
-- title:
--   Gal D: key
-- statement:
--   The Gal D construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelGaloisComparisonMatrix.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelGaloisComparisonMatrix.lean#L43-L61

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_d3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBreuilKisinHomUniformizerFrobeniusLeStatement
import Definitions.hex_19.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinTwoHomsERegularAssociatedStatement
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopBasisDiscRegularStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelGaloisComparisonMatrix
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key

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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.GalD

theorem GlobalTheory.BSP.GalD.key {R : Type} [CommRing R] {n : Type} [Fintype n] {P YG Ya U UG Bi Bg ε : Matrix n n R}
    {L e ge t gt : R} {N : ℕ} (hc : L * ge ^ (2 * N) * e ^ (2 * N) ∈ nonZeroDivisors R)
    (hY : U * Bi = (L * e ^ (2 * N)) • Ya) (hYG : UG * Bg = (L * ge ^ (2 * N)) • YG)
    (hgal : (e * t) ^ N • (P * UG) = (ge * gt) ^ N • U) (hR : ge ^ N • (Bi * ε) = e ^ N • Bg) :
    t ^ N • (P * YG) = gt ^ N • (Ya * ε) := by sorry
