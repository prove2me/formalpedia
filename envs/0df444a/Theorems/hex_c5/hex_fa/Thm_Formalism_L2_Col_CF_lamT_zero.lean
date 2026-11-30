-- Prove2me | Theorems.hex_c5.hex_fa.Thm_Formalism_L2_Col_CF_lamT_zero
-- name    : Formalism.L2.Col.CF.lamT_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:30.95361+00:00
-- url     : https://prove2.me/theorems/c5faf8e8-7738-57a8-8ca6-b2a2a9817c78
-- title:
--   CF: lam T zero
-- statement:
--   The CF construction uses the lam T zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedCF.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedCF.lean#L68-L70

import Definitions.hex_d2.hex_77.Def_Formalism_LocalToGlobal_Columns_TiedRec
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_42.hex_c5.Def_Formalism_LocalToGlobal_Columns_TiedCF
import Theorems.hex_63.hex_0a.Thm_Formalism_L2_Forms_lamT_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Col Formalism.L2.Col.CF
open Formalism.L2.Forms
variable (D : ColRec)
variable {D}

theorem Formalism.L2.Col.CF.lamT_zero (u : D.what₂.Word) : lamT u 0 = (D.fm u).lam 0 := by sorry
