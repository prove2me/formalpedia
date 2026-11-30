-- Prove2me | Theorems.hex_a8.hex_61.Thm_Formalism_L2_Th1_A_WpSh_uPow_neg_four
-- name    : Formalism.L2.Th1.A.WpSh.uPow_neg_four
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:39:45.340119+00:00
-- url     : https://prove2.me/theorems/a8612f61-61a8-430c-8bec-3dcf656a5c00
-- title:
--   Wp Sh: u Pow neg four
-- statement:
--   The Wp Sh construction uses the u Pow neg four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/WpShape.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/WpShape.lean#L49-L51

import Definitions.hex_f7.hex_45.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementI
import Definitions.hex_94.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementT
import Definitions.hex_8c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_Laurent
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_d0.hex_65.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_WpShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.WpSh
variable {K : Type u} [Field K]

theorem Formalism.L2.Th1.A.WpSh.uPow_neg_four : (uPow (-2 - 1 - 1) : LaurentSeries K) = uPow (-1) ^ 4 := by sorry
