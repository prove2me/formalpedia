-- Prove2me | Theorems.hex_84.hex_1e.Thm_P2M_GlobalTheory_BSP_norm_hf_g_X_and___le_67b4dbe0e9cc
-- name    : P2M_GlobalTheory_BSP_norm_hf_g_X_and___le_67b4dbe0e9cc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:45:50.175337+00:00
-- url     : https://prove2.me/theorems/841e4ac2-6132-5167-899a-fa0d35121f68
-- title:
--   P2 M Global Theory BSP norm hf g X and   le 67b4dbe0e9cc: P2 M Global Theory BSP norm hf g X and   le 67b4dbe0e9cc
-- statement:
--   The P2 M Global Theory BSP norm hf g X and   le 67b4dbe0e9cc construction uses the P2 M Global Theory BSP norm hf g X and   le 67b4dbe0e9cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormBreuilKisinHomUniformizerFrobeniusLe.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormBreuilKisinHomUniformizerFrobeniusLe.lean#L17-L41

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_19.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinTwoHomsERegularAssociatedStatement
import Definitions.hex_79.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinNormEisensteinLeRadiusStatement
import Definitions.hex_c6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBreuilKisinHomUniformizerFrobeniusLe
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

theorem P2M_GlobalTheory_BSP_norm_hf_g_X_and___le_67b4dbe0e9cc : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B : Obj l ↥(OL K)) (f g : Hom bk.prism B), ‖toDisc l (BK.hf f X) bk.ρ₀ (BK.hf g X)‖ ≤ bk.ρ₀ ∧ ‖toDisc l (BK.hf f X) bk.ρ₀ (B.D.φ (BK.hf f X))‖ ≤ bk.ρ₀ := by sorry

alias «GlobalTheory».«BSP».«norm_hf_g_X_and_φ_le» := P2M_GlobalTheory_BSP_norm_hf_g_X_and___le_67b4dbe0e9cc
