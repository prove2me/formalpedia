-- Prove2me | Theorems.hex_6a.hex_73.Thm_GlobalTheory_T_wittVector_map_breuilKisin_ev_eq
-- name    : GlobalTheory.T.wittVector_map_breuilKisin_ev_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:38:54.375535+00:00
-- url     : https://prove2.me/theorems/6a735900-4d49-54fc-8f96-0c888d4a6e74
-- title:
--   T: witt Vector map breuil Kisin ev eq
-- statement:
--   The T construction uses the witt Vector map breuil Kisin ev eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittVectorMapBreuilKisinEvEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittVectorMapBreuilKisinEvEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_46.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorMapBreuilKisinEvEq
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorMapBreuilKisinEvEqStatement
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

theorem GlobalTheory.T.wittVector_map_breuilKisin_ev_eq : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (O : Type) [CommRing O] [IsDomain O] [CharP O l] [PerfectRing O l] (ψ ψ' : OCb l →+* O), ψ bk.flat ≠ 0 → IsAdicComplete (Ideal.span {ψ bk.flat}) O → (∀ s : bk.S, ψ ((bk.ev s).coeff 0) = ψ' ((bk.ev s).coeff 0)) → ∀ s : bk.S, WittVector.map ψ (bk.ev s) = WittVector.map ψ' (bk.ev s) := by sorry
