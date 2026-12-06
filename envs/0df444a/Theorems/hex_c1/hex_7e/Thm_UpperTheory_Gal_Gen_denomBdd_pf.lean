-- Prove2me | Theorems.hex_c1.hex_7e.Thm_UpperTheory_Gal_Gen_denomBdd_pf
-- name    : UpperTheory.Gal.Gen.denomBdd_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:42:32.661875+00:00
-- url     : https://prove2.me/theorems/c17ead90-77d7-550a-9eb6-defd717d35f5
-- title:
--   Gen: denom Bdd pf
-- statement:
--   The Gen construction uses the denom Bdd pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/DenomBdd.lean#L77-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/DenomBdd.lean#L77-L124

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOpenSubgroupCharacterKernel
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_DenomBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory.Gal.Gen
open GlobalTheory.CongW (IntMat)
open UpperTheory.Gal.Gen.IntegralMatrixDenominatorBound

theorem UpperTheory.Gal.Gen.denomBdd_pf :
    UpperTheory.Gal.Gen.DenomBdd := by sorry
