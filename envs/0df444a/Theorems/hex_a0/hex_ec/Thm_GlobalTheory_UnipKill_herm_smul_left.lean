-- Prove2me | Theorems.hex_a0.hex_ec.Thm_GlobalTheory_UnipKill_herm_smul_left
-- name    : GlobalTheory.UnipKill.herm_smul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:19:21.948488+00:00
-- url     : https://prove2.me/theorems/a0ec5281-6fb0-5df7-ab3f-d9b9fe268e99
-- title:
--   Unip Kill: herm smul left
-- statement:
--   The Unip Kill construction uses the herm smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L38-L40

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_HermModel_herm_smul_left
import Theorems.hex_e4.hex_20.Thm_GlobalTheory_SelfCube_herm_smul_left
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_UnRep_ReflStep_herm_smul_left
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (G : Matrix (Fin N) (Fin N) E)

theorem GlobalTheory.UnipKill.herm_smul_left (c : E) (x y : Fin N → E) : herm G (c • x) y = c * herm G x y := by sorry
