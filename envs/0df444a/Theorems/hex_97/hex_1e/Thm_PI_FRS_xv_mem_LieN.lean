-- Prove2me | Theorems.hex_97.hex_1e.Thm_PI_FRS_xv_mem_LieN
-- name    : PI.FRS.xv_mem_LieN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:53:53.18495+00:00
-- url     : https://prove2.me/theorems/971e53b3-38c9-4360-b54b-56ea9e306bd4
-- title:
--   FRS: xv mem Lie N
-- statement:
--   The FRS construction uses the xv mem Lie N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/XvMemLieN.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/XvMemLieN.lean#L15-L36

import Mathlib
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_f1.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_XvMemLieN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.FRS.xv_mem_LieN (F : FlagG S r T) (n : ℕ) (x v : S.V) (hx : x ∈ F.Xa (n + 1))
    (hv : ∀ y ∈ F.Xa (n + 1), S.hT v y = 0) : xv S x v ∈ F.LieN := by sorry
