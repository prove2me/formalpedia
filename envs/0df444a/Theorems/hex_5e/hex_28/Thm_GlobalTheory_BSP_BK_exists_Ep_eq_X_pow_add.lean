-- Prove2me | Theorems.hex_5e.hex_28.Thm_GlobalTheory_BSP_BK_exists_Ep_eq_X_pow_add
-- name    : GlobalTheory.BSP.BK.exists_Ep_eq_X_pow_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:24:33.204479+00:00
-- url     : https://prove2.me/theorems/5e28484e-7e3b-584c-a853-42511def1f1c
-- title:
--   BK: exists Ep eq X pow add
-- statement:
--   The BK construction uses the exists Ep eq X pow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormEisensteinMulClosedDiscEqRpow.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormEisensteinMulClosedDiscEqRpow.lean#L16-L28

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinClosedDiscNormMulMultiplicativeStatement
import Definitions.hex_0b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormCoeffWittDiscStatement
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFactsStatement
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Definitions.hex_30.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEisensteinMulClosedDiscEqRpow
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.BK.exists_Ep_eq_X_pow_add {l : ℕ} [Fact l.Prime] {K : FinExt l} (bk : BK K) :
    ∃ q : Polynomial (Wq l bk.a),
      bk.Ep = Polynomial.X ^ bk.Ep.natDegree + Polynomial.C (l : Wq l bk.a) * q := by sorry
