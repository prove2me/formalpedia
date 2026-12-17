-- Prove2me | Theorems.hex_4a.hex_55.Thm_GlobalTheory_SwapTrue_rename_lin_comp
-- name    : GlobalTheory.SwapTrue.rename_lin_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:18:08.746191+00:00
-- url     : https://prove2.me/theorems/4a5512e8-1360-5256-802e-6edad93d76ec
-- title:
--   Swap True: rename lin comp
-- statement:
--   The Swap True construction uses the rename lin comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L50-L53

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ArInt GlobalTheory.CovTest
open GlobalTheory GlobalTheory.SwapTrue
variable {ι : Type} {N j : ℕ}

theorem GlobalTheory.SwapTrue.rename_lin_comp {κ ι : Type} [Fintype κ] [Fintype ι] (e : κ ≃ ι) (f : ι → ℝ) :
    rename e (lin fun z => f (e z)) = lin f := by sorry
