-- Prove2me | Theorems.hex_da.hex_18.Thm_GlobalTheory_AinfK_summ_haus
-- name    : GlobalTheory.AinfK.summ_haus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:32:40.085419+00:00
-- url     : https://prove2.me/theorems/da182b3e-a6da-5f99-9a28-aced63c8deae
-- title:
--   Ainf K: summ haus
-- statement:
--   The Ainf K construction uses the summ haus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L411-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L411-L423

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable {π : ↥(OL K)} (hπ : Irreducible π)
include hπ
open GlobalTheory.Per.AinfComplete

theorem GlobalTheory.AinfK.summ_haus {y : AK K} (hy : ¬ IsUnit (red K y)) :
    Summ y ∧ IsHausdorff (Ideal.span {inO K π, y}) (AK K) := by sorry
