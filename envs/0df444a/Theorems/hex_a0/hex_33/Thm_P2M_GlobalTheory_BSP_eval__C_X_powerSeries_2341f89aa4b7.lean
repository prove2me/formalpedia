-- Prove2me | Theorems.hex_a0.hex_33.Thm_P2M_GlobalTheory_BSP_eval__C_X_powerSeries_2341f89aa4b7
-- name    : P2M_GlobalTheory_BSP_eval__C_X_powerSeries_2341f89aa4b7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:43:14.051561+00:00
-- url     : https://prove2.me/theorems/a033a234-b557-522c-8fa8-30788b428a2f
-- title:
--   P2 M Global Theory BSP eval  C X power Series 2341f89aa4b7: P2 M Global Theory BSP eval  C X power Series 2341f89aa4b7
-- statement:
--   The P2 M Global Theory BSP eval  C X power Series 2341f89aa4b7 construction uses the P2 M Global Theory BSP eval  C X power Series 2341f89aa4b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinApproxRootImageIndep.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinApproxRootImageIndep.lean#L47-L53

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

theorem P2M_GlobalTheory_BSP_eval__C_X_powerSeries_2341f89aa4b7 {W : Type} [CommRing W] (P : Polynomial W) :
    Polynomial.eval₂ (PowerSeries.C : W →+* W⟦X⟧) X P = (P : W⟦X⟧) := by sorry

alias «GlobalTheory».«BSP».«eval₂_C_X_powerSeries» := P2M_GlobalTheory_BSP_eval__C_X_powerSeries_2341f89aa4b7
