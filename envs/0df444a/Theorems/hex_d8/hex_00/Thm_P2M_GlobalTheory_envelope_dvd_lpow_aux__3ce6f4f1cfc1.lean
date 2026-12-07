-- Prove2me | Theorems.hex_d8.hex_00.Thm_P2M_GlobalTheory_envelope_dvd_lpow_aux__3ce6f4f1cfc1
-- name    : P2M_GlobalTheory_envelope_dvd_lpow_aux__3ce6f4f1cfc1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:46:08.751825+00:00
-- url     : https://prove2.me/theorems/d8001572-e710-5229-a914-91e1e7ac584e
-- title:
--   P2 M Global Theory envelope dvd lpow aux  3ce6f4f1cfc1: P2 M Global Theory envelope dvd lpow aux  3ce6f4f1cfc1
-- statement:
--   The P2 M Global Theory envelope dvd lpow aux  3ce6f4f1cfc1 construction uses the P2 M Global Theory envelope dvd lpow aux  3ce6f4f1cfc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopeFrobeniusSolutionsPowDvd.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopeFrobeniusSolutionsPowDvd.lean#L18-L20

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdLOfGaloisSectionsBreuilKisinCoproductStatement
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopBasisDiscRegularStatement
import Definitions.hex_ac.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopeFrobeniusSolutionsPowDvd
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
open GlobalTheory

theorem P2M_GlobalTheory_envelope_dvd_lpow_aux__3ce6f4f1cfc1 {R : Type} [CommRing R] (L w z : R) (k : ℕ)
    (hL : ∀ x : R, L * x = 0 → x = 0) (h : L * w = L ^ (k + 1) * z) : L ^ k ∣ w := by sorry

alias «GlobalTheory».«envelope_dvd_lpow_aux₂» := P2M_GlobalTheory_envelope_dvd_lpow_aux__3ce6f4f1cfc1
