-- Prove2me | Theorems.hex_b9.hex_a0.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Cong_ann_le_ann
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.Cong.ann_le_ann
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:07:08.607474+00:00
-- url     : https://prove2.me/theorems/b9a0ac39-12ea-51ca-9d19-eba5556b007d
-- title:
--   Cong: ann le ann
-- statement:
--   The Cong construction uses the ann le ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleCong.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleCong.lean#L35-L39

import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_b9.hex_53.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleCong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open Formalism.MainNotions.V.Pf.V2.Calc.Cong
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

theorem Formalism.MainNotions.V.Pf.V2.Calc.Cong.ann_le_ann (F : GMod B R k) (s : R) (d : Deg k) : F.Ann ≤ (F.ann s d).Ann := by sorry
