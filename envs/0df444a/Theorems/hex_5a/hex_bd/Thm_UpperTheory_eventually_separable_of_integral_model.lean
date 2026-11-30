-- Prove2me | Theorems.hex_5a.hex_bd.Thm_UpperTheory_eventually_separable_of_integral_model
-- name    : UpperTheory.eventually_separable_of_integral_model
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:45:00.303546+00:00
-- url     : https://prove2.me/theorems/5abdd391-5c1a-5fa1-a9f1-3a32f3a9491e
-- title:
--   Upper Theory: eventually separable of integral model
-- statement:
--   The Upper Theory construction uses the eventually separable of integral model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/EventuallySeparableOfIntegralModel.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/EventuallySeparableOfIntegralModel.lean#L33-L47

import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_5e.hex_62.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_EventuallySeparableOfIntegralModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct

theorem UpperTheory.eventually_separable_of_integral_model :
    ∀ (E : Type) [Field E] [NumberField E] (P : E[X]), P.Separable → ∀ᶠ w : Pl E in cofinite,
        ∀ Q : (Ov E w)[X], Q.map (Ov E w).subtype = P.map (algebraMap E (w.adicCompletion E)) → Q.Separable := by sorry
