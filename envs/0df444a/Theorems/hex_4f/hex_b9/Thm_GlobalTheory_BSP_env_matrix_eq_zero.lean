-- Prove2me | Theorems.hex_4f.hex_b9.Thm_GlobalTheory_BSP_env_matrix_eq_zero
-- name    : GlobalTheory.BSP.env_matrix_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:40:58.93711+00:00
-- url     : https://prove2.me/theorems/4fb990d8-a997-53ce-8971-2c7703748a23
-- title:
--   BSP: env matrix eq zero
-- statement:
--   The BSP construction uses the env matrix eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedHomComparisonCompatibleEnvelope.lean#L49-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedHomComparisonCompatibleEnvelope.lean#L49-L63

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

theorem GlobalTheory.BSP.env_matrix_eq_zero {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K}
    (En : Env bk bk.prism (bk.toP bk.E) (bk.toP X)) {d d' : ℕ} (S : Strat bk d) (S' : Strat bk d')
    (Δ : Matrix (Fin d') (Fin d) En.Q.A)
    (h1 : BK.hf En.inr bk.E ^ S.a • (S'.A.map (BK.hf En.inl) * Δ.map En.Q.D.φ) =
      BK.hf En.inl bk.E ^ S'.a • (Δ * S.A.map (BK.hf En.inr)))
    (hσ : ∀ (g : ↥(GK K)) (σ : Hom En.Q (ainfObj K)), σ.comp En.inl = bk.ι →
      σ.comp En.inr = (ainfHom K g).comp bk.ι → Δ.map σ.f = 0) : Δ = 0 := by sorry
