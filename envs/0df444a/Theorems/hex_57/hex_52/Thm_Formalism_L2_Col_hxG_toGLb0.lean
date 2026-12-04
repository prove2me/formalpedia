-- Prove2me | Theorems.hex_57.hex_52.Thm_Formalism_L2_Col_hxG_toGLb0
-- name    : Formalism.L2.Col.hxG_toGLb0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:41:19.823315+00:00
-- url     : https://prove2.me/theorems/57528e3a-c8fc-50df-9c15-ca3e8266a3a2
-- title:
--   Col: hx G to GLb0
-- statement:
--   The Col construction uses the hx G to GLb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvG.lean#L111-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvG.lean#L111-L125

import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec}

theorem Formalism.L2.Col.hxG_toGLb0 (γ : UJ (CF.sigD D : D.host.E →+* D.host.E) (CF.gramN D 0 (Nat.zero_le _))) :
    Formalism.L2.Herm.toGLb ((D.sp.X 0).frame.reindex (finCongr D.sp.rank0)) (hxG 0 (Nat.zero_le _) γ).1 =
      Formalism.L2.Forms.reGL (Formalism.L2.Forms.rank_eq_first_level D.R).symm _ γ.1 := by sorry
