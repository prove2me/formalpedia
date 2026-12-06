-- Prove2me | Theorems.hex_db.hex_0a.Thm_GlobalTheory_T_isPrismCover_of_stable_maximal_map_ne_top
-- name    : GlobalTheory.T.isPrismCover_of_stable_maximal_map_ne_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:10:05.773075+00:00
-- url     : https://prove2.me/theorems/db0ab72f-e858-537e-9555-4cfa3b4c60b4
-- title:
--   T: is Prism Cover of stable maximal map ne top
-- statement:
--   The T construction uses the is Prism Cover of stable maximal map ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPrismCoverOfStableMaximalMapNeTopStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPrismCoverOfStableMaximalMapNeTopStatement.lean#L8-L9

import Mathlib
import Definitions.hex_02.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverOfStableMaximalMapNeTop
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverOfStableMaximalMapNeTopStatement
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

theorem GlobalTheory.T.isPrismCover_of_stable_maximal_map_ne_top : ∀ (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] (B C : Obj l R) (h : Hom B C), Stable h → (∀ 𝔪 : Ideal B.A, 𝔪.IsMaximal → 𝔪.map h.f ≠ ⊤) → Cover h := by sorry
