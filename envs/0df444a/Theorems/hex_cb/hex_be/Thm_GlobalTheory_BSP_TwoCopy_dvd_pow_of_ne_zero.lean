-- Prove2me | Theorems.hex_cb.hex_be.Thm_GlobalTheory_BSP_TwoCopy_dvd_pow_of_ne_zero
-- name    : GlobalTheory.BSP.TwoCopy.dvd_pow_of_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:44:26.099579+00:00
-- url     : https://prove2.me/theorems/cbbe86ec-3b3a-56c9-a030-2f166baa1000
-- title:
--   Two Copy: dvd pow of ne zero
-- statement:
--   The Two Copy construction uses the dvd pow of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltInvariantMemReductionOfFrobeniusEquation.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltInvariantMemReductionOfFrobeniusEquation.lean#L19-L32

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescentOfPointsKilledStatement
import Definitions.hex_a7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentFieldStatement
import Definitions.hex_37.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueTiltInjectiveRetractStatement
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixFlatOfTiltMapsAgreeStatement
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFactsStatement
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_83.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantMemReductionOfFrobeniusEquation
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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.TwoCopy
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.BSP.TwoCopy.dvd_pow_of_ne_zero {π b : OCb l} (hπ : IsHausdorff (Ideal.span {π}) (OCb l)) (hb : b ≠ 0) :
    ∃ n : ℕ, b ∣ π ^ n := by sorry
