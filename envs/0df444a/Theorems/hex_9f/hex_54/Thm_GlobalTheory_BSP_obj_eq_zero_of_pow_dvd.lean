-- Prove2me | Theorems.hex_9f.hex_54.Thm_GlobalTheory_BSP_obj_eq_zero_of_pow_dvd
-- name    : GlobalTheory.BSP.obj_eq_zero_of_pow_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:40:59.987067+00:00
-- url     : https://prove2.me/theorems/9f5474e0-e479-5af2-b64f-c48226463b80
-- title:
--   BSP: obj eq zero of pow dvd
-- statement:
--   The BSP construction uses the obj eq zero of pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedHomComparisonCompatibleEnvelope.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedHomComparisonCompatibleEnvelope.lean#L34-L40

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_27.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixPhiEquationToFamilyEquationStatement
import Definitions.hex_98.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedHomDefectFrobeniusEquationStatement
import Definitions.hex_54.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopeFrobeniusSolutionsPowDvdStatement
import Definitions.hex_19.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinTwoHomsERegularAssociatedStatement
import Definitions.hex_04.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedHomComparisonCompatibleEnvelope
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

theorem GlobalTheory.BSP.obj_eq_zero_of_pow_dvd {l : ℕ} [Fact l.Prime] {K : FinExt l} (B : Obj l ↥(OL K)) (x : B.A)
    (hk : ∀ k : ℕ, ((l : ℕ) : B.A) ^ k ∣ x) : x = 0 := by sorry
