-- Prove2me | Theorems.hex_a0.hex_a9.Thm_UpperTheory_Kd_C7_pLocu
-- name    : UpperTheory.Kd.C7.pLocu
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:59:13.146124+00:00
-- url     : https://prove2.me/theorems/a0a9d4e0-c55e-5693-ae21-f6c3e41b295d
-- title:
--   C7: p Locu
-- statement:
--   The C7 construction uses the p Locu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/NormFactorLeOne.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/NormFactorLeOne.lean#L162-L164

import Definitions.hex_a8.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_MemOfMulMem
import Definitions.hex_44.hex_98.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FrobEx
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_f7.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaElementsUnramifiedOrdinaryOfEulerSystemInert
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonvanishingTransferCharacterSumsPowerSeriesStatement
import Definitions.hex_89.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientCharTrivialInertiaCyclotomicTowerStatement
import Definitions.hex_02.hex_88.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormFactorLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7

theorem UpperTheory.Kd.C7.pLocu :
    GlobalTheory.KZ.ZetaEulerSystemNonvanishing GlobalTheory.KZ.Pin7 := by sorry
