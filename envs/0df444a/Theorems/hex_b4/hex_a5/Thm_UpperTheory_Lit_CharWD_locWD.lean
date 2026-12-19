-- Prove2me | Theorems.hex_b4.hex_a5.Thm_UpperTheory_Lit_CharWD_locWD
-- name    : UpperTheory.Lit.CharWD.locWD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:14:23.603386+00:00
-- url     : https://prove2.me/theorems/b4a5119d-1928-55fb-8d00-feee76a05629
-- title:
--   Char WD: loc WD
-- statement:
--   The Char WD construction uses the loc WD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/ContinuousRankOneRep.lean#L311-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/ContinuousRankOneRep.lean#L311-L313

import Definitions.hex_08.hex_3a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ChBasic
import Definitions.hex_c7.hex_a5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ChCoef
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbitAlt
import Definitions.hex_31.hex_74.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_WdAtModel
import Definitions.hex_9f.hex_ce.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ArtNorm
import Definitions.hex_24.hex_50.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ExField
import Definitions.hex_34.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbit
import Definitions.hex_7f.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaWDUnr
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaDeRham
import Definitions.hex_c7.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteEmb
import Definitions.hex_45.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_EpsArt
import Definitions.hex_1e.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaCyc
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRecLawsSuppUnitSurj
import Definitions.hex_2e.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ContinuousRankOneRep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal
open GlobalTheory.LocLanglands GlobalTheory.Published GlobalTheory.Pst GlobalTheory.TripleGal UpperTheory.V.W UpperTheory.V
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open UpperTheory.Lit.CharWD

theorem UpperTheory.Lit.CharWD.locWD :
    GlobalArtinReciprocity → HeckeLAdicCharacterDeRham → DeRhamPotSemistable → LocWD := by sorry
