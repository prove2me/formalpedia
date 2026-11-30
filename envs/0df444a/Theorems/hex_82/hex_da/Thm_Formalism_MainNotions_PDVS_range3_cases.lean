-- Prove2me | Theorems.hex_82.hex_da.Thm_Formalism_MainNotions_PDVS_range3_cases
-- name    : Formalism.MainNotions.PDVS.range3_cases
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:07:53.047919+00:00
-- url     : https://prove2.me/theorems/82da3146-c8f4-55ab-bd95-389019b44946
-- title:
--   PDVS: range3 cases
-- statement:
--   The PDVS construction uses the range3 cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FunctionModelRallisFromInputs.lean#L484-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FunctionModelRallisFromInputs.lean#L484-L490

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] Loc2.gaGrp Loc2.msQ
open NumberField IsDedekindDomain
variable {D : D7} {X : ThetaX D}

theorem Formalism.MainNotions.PDVS.range3_cases (A B : TH.HSp D) (t' : ℕ) :
    Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∨ A.rank < t' ∨ (0 < Formalism.MainNotions.SchurIrreducible.wittIdx B ∧ t' ≤ A.rank) := by sorry
