-- Prove2me | Theorems.hex_65.hex_3e.Thm_GlobalTheory_UnipKill_herm_mulVec_mulVec_eq_zero
-- name    : GlobalTheory.UnipKill.herm_mulVec_mulVec_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:51:54.130751+00:00
-- url     : https://prove2.me/theorems/653e0af2-fe1d-5186-a67a-c5bf1da18ccc
-- title:
--   Unip Kill: herm mul Vec mul Vec eq zero
-- statement:
--   The Unip Kill construction uses the herm mul Vec mul Vec eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L119-L121

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem GlobalTheory.UnipKill.herm_mulVec_mulVec_eq_zero {A : Matrix (Fin N) (Fin N) E} (hA : IsSkew G A)
    (h2 : A * A = 0) (x y : Fin N → E) : herm G (A.mulVec x) (A.mulVec y) = 0 := by sorry
