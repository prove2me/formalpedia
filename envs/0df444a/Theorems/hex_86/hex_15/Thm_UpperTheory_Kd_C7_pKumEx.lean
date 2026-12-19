-- Prove2me | Theorems.hex_86.hex_15.Thm_UpperTheory_Kd_C7_pKumEx
-- name    : UpperTheory.Kd.C7.pKumEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:48:38.215891+00:00
-- url     : https://prove2.me/theorems/861551fb-0dfb-5722-8b34-42c9090eb201
-- title:
--   C7: p Kum Ex
-- statement:
--   The C7 construction uses the p Kum Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/ExistsTau.lean#L88-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/ExistsTau.lean#L88-L146

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_37.hex_02.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PConj
import Definitions.hex_b1.hex_43.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_KumAlg
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
import Definitions.hex_f2.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PolyEx
import Definitions.hex_44.hex_98.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FrobEx
import Definitions.hex_c8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerElementFixedFieldClosedSubgroupStatement
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernelStatement
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_ExistsTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7

theorem UpperTheory.Kd.C7.pKumEx :
    UpperTheory.Kd.C7.SKumEx := by sorry
