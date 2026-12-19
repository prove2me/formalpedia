-- Prove2me | Theorems.hex_a6.hex_bd.Thm_UpperTheory_Kd_C7_pDiv
-- name    : UpperTheory.Kd.C7.pDiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T18:38:16.320906+00:00
-- url     : https://prove2.me/theorems/a6bd3ba0-9023-55d2-8ee7-ec7c0197d558
-- title:
--   C7: p Div
-- statement:
--   The C7 construction uses the p Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/DivEqZeroOfCg.lean#L49-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/DivEqZeroOfCg.lean#L49-L207

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_47.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_CardUn
import Definitions.hex_c0.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_SplitPow
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DivAlg
import Definitions.hex_cf.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DivEqZeroOfCg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
set_option maxHeartbeats 800000

theorem UpperTheory.Kd.C7.pDiv :
    UpperTheory.Kd.C7.SDiv := by sorry
