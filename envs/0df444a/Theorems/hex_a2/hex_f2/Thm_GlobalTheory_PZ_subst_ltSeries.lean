-- Prove2me | Theorems.hex_a2.hex_f2.Thm_GlobalTheory_PZ_subst_ltSeries
-- name    : GlobalTheory.PZ.subst_ltSeries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:54:03.05282+00:00
-- url     : https://prove2.me/theorems/a2f2fbc7-cd53-5e11-85df-65cfb2a09529
-- title:
--   PZ: subst lt Series
-- statement:
--   The PZ construction uses the subst lt Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateEndomorphismUnique.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateEndomorphismUnique.lean#L31-L36

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUnique
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_AcrisK_Ev_subst
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_DiscEval_IsEval_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.PZ
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)

theorem GlobalTheory.PZ.subst_ltSeries (π : ↥(OL K)) {φ : PowerSeries ↥(OL K)} (h : PowerSeries.constantCoeff φ = 0) :
    PowerSeries.subst φ (ltSeries K π) = PowerSeries.C π * φ + φ ^ resCard K := by sorry
