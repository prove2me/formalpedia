-- Prove2me | Theorems.hex_63.hex_eb.Thm_GlobalTheory_GeneratorsAtPoint_nuGe_famCast
-- name    : GlobalTheory.GeneratorsAtPoint.nuGe_famCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:54:44.509486+00:00
-- url     : https://prove2.me/theorems/63eb1c27-dab1-59ae-8fb9-00d78ff4b246
-- title:
--   Generators At Point: nu Ge fam Cast
-- statement:
--   The Generators At Point construction uses the nu Ge fam Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsUnitOfPrimeNe.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsUnitOfPrimeNe.lean#L48-L52

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_b1.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CmLiftConditionOfLaws
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_fd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowPELOfLaws
import Definitions.hex_8f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImportsTer
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DescentIdFOfLaws
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGermLinearMap
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsUnitOfPrimeNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.GeneratorsAtPoint

theorem GlobalTheory.GeneratorsAtPoint.nuGe_famCast {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {Dd : DegData V (maximalIdeal V)} {Q : Dd.toPre.X → ℤ} {K : Type} [Field K] [Algebra (FractionRing V) K]
    {v : AddValuation K (WithTop ℚ)} {k k' : ℕ} (e : k = k') {s : Fam Dd.toPre K k} {r : ℚ}
    (h : NuGe Dd Q K v k s r) : NuGe Dd Q K v k' (famCast e s) r := by sorry
