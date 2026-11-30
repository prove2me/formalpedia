-- Prove2me | Theorems.hex_83.hex_d7.Thm_GlobalTheory_FormTies_ringOfIntegersAlgebra_eq
-- name    : GlobalTheory.FormTies.ringOfIntegersAlgebra_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:32:55.912736+00:00
-- url     : https://prove2.me/theorems/83d701da-2e4d-529b-85d4-0d961f30f195
-- title:
--   Form Ties: ring Of Integers Algebra eq
-- statement:
--   The Form Ties construction uses the ring Of Integers Algebra eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IndexBoundAtLargerField.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IndexBoundAtLargerField.lean#L18-L24

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Definitions.hex_ba.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IndexBoundAtLargerField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies
open scoped TensorProduct
open GlobalTheory GlobalTheory.FormTies

theorem GlobalTheory.FormTies.ringOfIntegersAlgebra_eq {F K : Type} [Field F] [Field K] [Algebra F K] (A : Algebra (𝓞 F) (𝓞 K))
    (h : ∀ x : 𝓞 F, ((@algebraMap (𝓞 F) (𝓞 K) _ _ A x : 𝓞 K) : K) = algebraMap F K (x : F)) :
    A = NumberField.inst_ringOfIntegersAlgebra F K := by sorry
