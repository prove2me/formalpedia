-- Prove2me | Theorems.hex_af.hex_40.Thm_P2M_PI_FRS_ell__xv_80925d4e5801
-- name    : P2M_PI_FRS_ell__xv_80925d4e5801
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:31:26.026051+00:00
-- url     : https://prove2.me/theorems/af40217b-c0c9-521d-ad2e-90191ab38bb5
-- title:
--   P2 M PI FRS ell  xv 80925d4e5801: P2 M PI FRS ell  xv 80925d4e5801
-- statement:
--   The P2 M PI FRS ell  xv 80925d4e5801 construction uses the P2 M PI FRS ell  xv 80925d4e5801 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/XvMemLieN.lean#L51-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/XvMemLieN.lean#L51-L96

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

theorem P2M_PI_FRS_ell__xv_80925d4e5801 (hA : CoefAdd) (hS : CoefSmul) (hE : CoefE) (hL : CoefLow)
    (F : FlagG S r T) (F' : FlagG S r T') (c : Fin (r + 1) → E) (hs : SameFlag F F' c)
    (i : Fin r) (v : S.V) (hv : ∀ y ∈ F.Xa (i.val + 1), S.hT v y = 0) :
    F'.ell (xv S (F.e i) v) * c i.castSucc = c i.succ * S.hT v (F.fvec i.succ) := by sorry

alias «PI».«FRS».«ell'_xv» := P2M_PI_FRS_ell__xv_80925d4e5801
