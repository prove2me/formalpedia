-- Prove2me | Theorems.hex_6b.hex_4b.Thm_GlobalTheory_T_breuilKisinDisc_exists_const_add_X_mul
-- name    : GlobalTheory.T.breuilKisinDisc_exists_const_add_X_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:45:50.466978+00:00
-- url     : https://prove2.me/theorems/6b4b06d7-e7d8-5adf-ab37-0f2472740ee8
-- title:
--   T: breuil Kisin Disc exists const add X mul
-- statement:
--   The T construction uses the breuil Kisin Disc exists const add X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDiscExistsConstAddXMulStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDiscExistsConstAddXMulStatement.lean#L11-L12

import Mathlib
import Definitions.hex_fd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDiscExistsConstAddXMul
import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormCoeffWittDisc
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_c3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDiscExistsConstAddXMulStatement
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

theorem GlobalTheory.T.breuilKisinDisc_exists_const_add_X_mul : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), 0 < ρ → ρ < 1 → ∀ (κ : Disc l (0 : Wq l bk.a) 1 →+* bk.DS ρ), IsDiscMap (C : Wq l bk.a →+* bk.S) κ → ∀ x : bk.DS ρ, ∃ (c : Disc l (0 : Wq l bk.a) 1) (x₁ : bk.DS ρ), x = κ c + toDisc l (X : bk.S) ρ X * x₁ := by sorry
