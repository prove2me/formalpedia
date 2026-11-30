-- Prove2me | Theorems.hex_70.hex_a5.Thm_GlobalTheory_Dict_GPhi_natCast_mem_Mfr
-- name    : GlobalTheory.Dict.GPhi.natCast_mem_Mfr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:03:50.607594+00:00
-- url     : https://prove2.me/theorems/70a54432-359a-548b-bb0e-6ca1c490caf9
-- title:
--   GPhi: nat Cast mem Mfr
-- statement:
--   The GPhi construction uses the nat Cast mem Mfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/GphiEqSmulPhiF.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/GphiEqSmulPhiF.lean#L55-L57

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_ff.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LeSupOfCoprime
import Definitions.hex_95.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPointsStatement
import Definitions.hex_9f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSumStatement
import Definitions.hex_9f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GphiEqSmulPhiF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.GPhi
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.Dict.GPhi.natCast_mem_Mfr {H : Host E} (l : Geo.Tor.Level H) : (l.M : 𝓞 E) ∈ Mfr l := by sorry
