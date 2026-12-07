-- Prove2me | Theorems.hex_50.hex_c6.Thm_GlobalTheory_T_norm_breuilKisinHom_uniformizer_frobenius_le
-- name    : GlobalTheory.T.norm_breuilKisinHom_uniformizer_frobenius_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:47:06.507627+00:00
-- url     : https://prove2.me/theorems/50c6adef-17e2-5d35-9b43-b496c3689709
-- title:
--   T: norm breuil Kisin Hom uniformizer frobenius le
-- statement:
--   The T construction uses the norm breuil Kisin Hom uniformizer frobenius le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormBreuilKisinHomUniformizerFrobeniusLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormBreuilKisinHomUniformizerFrobeniusLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBreuilKisinHomUniformizerFrobeniusLe
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBreuilKisinHomUniformizerFrobeniusLeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_breuilKisinHom_uniformizer_frobenius_le : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B : Obj l ↥(OL K)) (f g : Hom bk.prism B), ‖toDisc l (BK.hf f X) bk.ρ₀ (BK.hf g X)‖ ≤ bk.ρ₀ ∧ ‖toDisc l (BK.hf f X) bk.ρ₀ (B.D.φ (BK.hf f X))‖ ≤ bk.ρ₀ := by sorry
