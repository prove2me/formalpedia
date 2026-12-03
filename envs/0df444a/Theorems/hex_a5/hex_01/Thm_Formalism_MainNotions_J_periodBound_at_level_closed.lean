-- Prove2me | Theorems.hex_a5.hex_01.Thm_Formalism_MainNotions_J_periodBound_at_level_closed
-- name    : Formalism.MainNotions.J.periodBound_at_level_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:50.901243+00:00
-- url     : https://prove2.me/theorems/a5017bdc-4c62-55a6-abe3-65d8a8ecda0f
-- title:
--   J: period Bound at level closed
-- statement:
--   The J construction uses the period Bound at level closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L29-L33

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.periodBound_at_level_closed {Dx : DivX D} {T : TwForms D} {X : ErrX D} {K : Formalism.MainNotions.G.Consts} {c : ErrC} (P : ParameterChoice' D L)
    (hD : DGamDef D) (hF : L.FDef) (hE : L.EDef X K c) (hN : NuAtTDef D L) (hG : LevelPrimeCoprimeStabiliser D) (hp : PeriodClassSumWeyl D)
    (h6T : TwistedChainIntegral D T) (hpT : TwistedPeriodIntegral D Dx T) (h5 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp D u)
    (h5T : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.TupleChainSharpColumnValuation Dx T u) (h6 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u) : PeriodBoundAtLevelPrime D L := by sorry
