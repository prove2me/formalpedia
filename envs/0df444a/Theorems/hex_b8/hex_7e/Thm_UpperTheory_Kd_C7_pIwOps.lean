-- Prove2me | Theorems.hex_b8.hex_7e.Thm_UpperTheory_Kd_C7_pIwOps
-- name    : UpperTheory.Kd.C7.pIwOps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:36:36.841516+00:00
-- url     : https://prove2.me/theorems/b87e96b3-4d30-51e2-b0cc-1f3fb84f54be
-- title:
--   C7: p Iw Ops
-- statement:
--   The C7 construction uses the p Iw Ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/IwOpsRedUn.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/IwOpsRedUn.lean#L21-L31

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_88.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_IwOpsRedUn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7

theorem UpperTheory.Kd.C7.pIwOps :
    UpperTheory.Kd.C7.SIwOps := by sorry
