-- Prove2me | Theorems.hex_a6.hex_46.Thm_GlobalTheory_BSP_eval_derivative_scaleRoots_mul
-- name    : GlobalTheory.BSP.eval_derivative_scaleRoots_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:12.257421+00:00
-- url     : https://prove2.me/theorems/a646492e-f1e9-5787-8f92-95f7489ae81f
-- title:
--   BSP: eval derivative scale Roots mul
-- statement:
--   The BSP construction uses the eval derivative scale Roots mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsApproxRootEisensteinAwayPrime.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsApproxRootEisensteinAwayPrime.lean#L11-L28

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BezoutEisensteinDerivativePrimePowStatement
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsApproxRootEisensteinAwayPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.eval_derivative_scaleRoots_mul {R : Type*} [CommRing R] (P : Polynomial R) (s x : R) :
    (Polynomial.derivative (P.scaleRoots s)).eval (s * x) =
      s ^ (P.natDegree - 1) * (Polynomial.derivative P).eval x := by sorry
