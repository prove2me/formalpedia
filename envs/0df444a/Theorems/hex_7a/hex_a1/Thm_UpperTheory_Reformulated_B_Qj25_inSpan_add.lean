-- Prove2me | Theorems.hex_7a.hex_a1.Thm_UpperTheory_Reformulated_B_Qj25_inSpan_add
-- name    : UpperTheory.Reformulated.B.Qj25.inSpan_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:38:32.210922+00:00
-- url     : https://prove2.me/theorems/7aa1b097-19ba-4fbc-9995-fe9251f4362d
-- title:
--   Qj25: in Span add
-- statement:
--   The Qj25 construction uses the in Span add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/InSpanAdd.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/InSpanAdd.lean#L9-L26

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qj25.inSpan_add :
    ∀ {R : Formalism.BasicNotions.Ranks} {H : Formalism.BasicNotions.Host R} {what₂ : Formalism.BasicNotions.Rows.Data R}
    (N : Formalism.BasicNotions.NData R H what₂) {i : N.Loc} {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i))
    (rep : X' → Formalism.MainNotions.N.GE N →* Formalism.MainNotions.N.MatN N i) {a b : X' → Formalism.MainNotions.N.MatN N i},
    Formalism.MainNotions.N.InSpan N i T' rep a →
      Formalism.MainNotions.N.InSpan N i T' rep b →
        Formalism.MainNotions.N.InSpan N i T' rep
          (a +
            b) := by sorry
