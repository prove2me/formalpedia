-- Prove2me | Theorems.hex_6d.hex_70.Thm_UpperTheory_V_Af_BA_Cx_smul_val
-- name    : UpperTheory.V.Af.BA.Cx.smul_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:03:50.445006+00:00
-- url     : https://prove2.me/theorems/6d70ca58-cd68-533d-b88a-81fc2e74cccd
-- title:
--   Cx: smul val
-- statement:
--   The Cx construction uses the smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TupleActions/InstMulActionTup.lean#L78-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TupleActions/InstMulActionTup.lean#L78-L78

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Theorems.hex_bd.hex_27.Thm_Formalism_L2_Col_DecoSet_smul_val
import Theorems.hex_0b.hex_66.Thm_UpperTheory_V_KH_Chain_smul_val
import Theorems.hex_3b.hex_60.Thm_UpperTheory_V_KT_Cell_smul_val
import Theorems.hex_37.hex_11.Thm_UpperTheory_V_KT_Simp_smul_val
import Theorems.hex_b4.hex_82.Thm_UpperTheory_V_KT_Sx_smul_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
open UpperTheory.V.Af.BA.Cx
variable {Γ I : Type} [Group Γ] [MulAction Γ I] (K : Cx Γ I)

theorem UpperTheory.V.Af.BA.Cx.smul_val {p : ℕ} (g : Γ) (t : K.Tup p) (j : Fin (p + 1)) : (g • t).1 j = g • t.1 j := by sorry
