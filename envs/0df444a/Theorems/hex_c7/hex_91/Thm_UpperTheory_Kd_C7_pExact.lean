-- Prove2me | Theorems.hex_c7.hex_91.Thm_UpperTheory_Kd_C7_pExact
-- name    : UpperTheory.Kd.C7.pExact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:26:52.330465+00:00
-- url     : https://prove2.me/theorems/c791c426-5033-5935-a4e1-c2935bd08d90
-- title:
--   C7: p Exact
-- statement:
--   The C7 construction uses the p Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/SubOneMemOfPow.lean#L276-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/SubOneMemOfPow.lean#L276-L300

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_97.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneAddXPowSubOneMem
import Definitions.hex_f5.hex_cb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowSubOneMem
import Definitions.hex_34.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_SubOneMemOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7

theorem UpperTheory.Kd.C7.pExact :
    UpperTheory.Kd.C7.SExact := by sorry
