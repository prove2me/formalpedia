-- Prove2me | Theorems.hex_ae.hex_72.Thm_GlobalTheory_FrobLiftUnr_not_dvd_pow_sub_one
-- name    : GlobalTheory.FrobLiftUnr.not_dvd_pow_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:20.22404+00:00
-- url     : https://prove2.me/theorems/ae728483-b06e-545e-9586-e06d4ebe5f4a
-- title:
--   Frob Lift Unr: not dvd pow sub one
-- statement:
--   The Frob Lift Unr construction uses the not dvd pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobInvMulMemIner.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobInvMulMemIner.lean#L61-L68

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_7e.hex_56.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtE
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_23.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobInvMulMemIner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.BKGal GlobalTheory.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobLiftUnr
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.FrobLiftUnr.not_dvd_pow_sub_one {d : ℕ} (hd : 0 < d) : ¬ l ∣ l ^ d - 1 := by sorry
