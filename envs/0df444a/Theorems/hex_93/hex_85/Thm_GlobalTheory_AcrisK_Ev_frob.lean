-- Prove2me | Theorems.hex_93.hex_85.Thm_GlobalTheory_AcrisK_Ev_frob
-- name    : GlobalTheory.AcrisK.Ev.frob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:22.190211+00:00
-- url     : https://prove2.me/theorems/9385a657-27a2-502c-88d1-23d5ea87017f
-- title:
--   Ev: frob
-- statement:
--   The Ev construction uses the frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKerPowDvd.lean#L352-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKerPowDvd.lean#L352-L354

import Mathlib
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.DiscEval
open GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AcrisK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
variable {K}
variable (K)
variable {K}

theorem GlobalTheory.AcrisK.Ev.frob {L : PowerSeries ↥K.1} {x : AK K} {y : BK K} (h : Ev L x y) : Ev L (frobq K x) (frobB K y) := by sorry
