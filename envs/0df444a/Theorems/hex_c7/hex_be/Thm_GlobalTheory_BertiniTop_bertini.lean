-- Prove2me | Theorems.hex_c7.hex_be.Thm_GlobalTheory_BertiniTop_bertini
-- name    : GlobalTheory.BertiniTop.bertini
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:09:46.820112+00:00
-- url     : https://prove2.me/theorems/c7be1d94-1116-5f30-81d7-86364653bc67
-- title:
--   Bertini Top: bertini
-- statement:
--   The Bertini Top construction uses the bertini property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BertiniSimpleZerosGenericSections.lean#L26-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BertiniSimpleZerosGenericSections.lean#L26-L62

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_dd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantDerivativeNeZero
import Definitions.hex_f2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeEqHilbertDegreeOfIsChowForm
import Definitions.hex_55.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImageBirationalLinearSystemEqSelfInt
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Definitions.hex_4d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOutsideImageIdealVanishingOnBoundaryStatement
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormFiniteFibresBirationalLinearSystemStatement
import Definitions.hex_d4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEliminationFormGeneralLinearFormsConeStatement
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionFiniteInOpenOffBadFormStatement
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionEtaleOfSquarefreeChowFormStatement
import Definitions.hex_0c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniSimpleZerosGenericSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
open GlobalTheory GlobalTheory.BertiniTop
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.BertiniTop.bertini : Quoted → Bertini := by sorry
