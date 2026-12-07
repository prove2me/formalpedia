-- Prove2me | Theorems.hex_73.hex_54.Thm_P2M_GlobalTheory_BSP_scaleRoots_derivative_eval__mul_b92dbee326c2
-- name    : P2M_GlobalTheory_BSP_scaleRoots_derivative_eval__mul_b92dbee326c2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:42:56.026169+00:00
-- url     : https://prove2.me/theorems/7354c409-518f-5667-91b5-b460a25ffddf
-- title:
--   P2 M Global Theory BSP scale Roots derivative eval  mul b92dbee326c2: P2 M Global Theory BSP scale Roots derivative eval  mul b92dbee326c2
-- statement:
--   The P2 M Global Theory BSP scale Roots derivative eval  mul b92dbee326c2 construction uses the P2 M Global Theory BSP scale Roots derivative eval  mul b92dbee326c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinApproxRootImageIndep.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinApproxRootImageIndep.lean#L13-L24

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BezoutEisensteinDerivativePrimePowStatement
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulSubMemOfRootsModPowStatement
import Definitions.hex_8a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismHomsAgreeWittAndModIdealStatement
import Definitions.hex_3c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinApproxRootImageIndep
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

theorem P2M_GlobalTheory_BSP_scaleRoots_derivative_eval__mul_b92dbee326c2 {W R : Type} [CommRing W] [CommRing R] (c : W →+* R) (P : Polynomial W)
    (s : W) (t : R) :
    c s * Polynomial.eval₂ c (c s * t) (Polynomial.derivative (P.scaleRoots s)) =
      c s ^ P.natDegree * Polynomial.eval₂ c t (Polynomial.derivative P) := by sorry

alias «GlobalTheory».«BSP».«scaleRoots_derivative_eval₂_mul» := P2M_GlobalTheory_BSP_scaleRoots_derivative_eval__mul_b92dbee326c2
