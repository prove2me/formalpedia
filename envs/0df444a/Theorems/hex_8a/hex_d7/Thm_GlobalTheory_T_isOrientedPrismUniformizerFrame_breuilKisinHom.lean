-- Prove2me | Theorems.hex_8a.hex_d7.Thm_GlobalTheory_T_isOrientedPrismUniformizerFrame_breuilKisinHom
-- name    : GlobalTheory.T.isOrientedPrismUniformizerFrame_breuilKisinHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:40:57.642427+00:00
-- url     : https://prove2.me/theorems/8ad735b7-27b4-5f1f-9666-b10c16e52ed1
-- title:
--   T: is Oriented Prism Uniformizer Frame breuil Kisin Hom
-- statement:
--   The T construction uses the is Oriented Prism Uniformizer Frame breuil Kisin Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsOrientedPrismUniformizerFrameBreuilKisinHomStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsOrientedPrismUniformizerFrameBreuilKisinHomStatement.lean#L8-L9

import Mathlib
import Definitions.hex_69.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOrientedPrismUniformizerFrameBreuilKisinHom
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOrientedPrismUniformizerFrameBreuilKisinHomStatement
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

theorem GlobalTheory.T.isOrientedPrismUniformizerFrame_breuilKisinHom : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B : Obj l ↥(OL K)) (f : Hom bk.prism B), IsFrame bk B (BK.hf f bk.E) (BK.hf f X) := by sorry
