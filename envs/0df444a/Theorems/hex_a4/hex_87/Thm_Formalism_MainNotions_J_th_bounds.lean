-- Prove2me | Theorems.hex_a4.hex_87.Thm_Formalism_MainNotions_J_th_bounds
-- name    : Formalism.MainNotions.J.th_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:22.194889+00:00
-- url     : https://prove2.me/theorems/a487724c-b3d0-5ccb-a008-31c5a66b518a
-- title:
--   J: th bounds
-- statement:
--   The J construction uses the th bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L537-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L537-L542

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.J.th_bounds : 0 < szTh L ∧ szTh L + L.sc.eps ≤ 1 ∧ L.sc.eps / 5 + szTh L ≤ 1 ∧
    2 + 8 * L.sc.eps + szTh L ≤ 3 ∧ L.sc.eps / 4 ≤ 1 ∧ L.sc.eps / 4 ≤ L.sc.eps / 3 := by sorry
