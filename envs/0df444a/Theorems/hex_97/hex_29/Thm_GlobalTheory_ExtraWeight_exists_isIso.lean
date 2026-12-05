-- Prove2me | Theorems.hex_97.hex_29.Thm_GlobalTheory_ExtraWeight_exists_isIso
-- name    : GlobalTheory.ExtraWeight.exists_isIso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:50:37.933747+00:00
-- url     : https://prove2.me/theorems/9729c98a-f12e-524d-91cb-9a8b13b6d8ed
-- title:
--   Extra Weight: exists is Iso
-- statement:
--   The Extra Weight construction uses the exists is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConjCmHalfIntegralGeneratorEqOneSub.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConjCmHalfIntegralGeneratorEqOneSub.lean#L36-L40

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_f1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NonemptyTorusAt
import Definitions.hex_73.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsRankOneCuspDataLogBounds
import Definitions.hex_7f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaBound
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_b2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSmulMemLattice
import Definitions.hex_1e.hex_d1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Parity
import Definitions.hex_df.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjHalfIntegralGenerator
import Definitions.hex_af.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjCmHalfIntegralGeneratorEqOneSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open GlobalTheory GlobalTheory.ExtraWeight
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ExtraWeight.exists_isIso (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) {ρ : ℕ} (cu : FJ.CuspFD X ρ) (hρ : 0 < ρ) :
    ∃ ξ : Fin r → E, X.IsIso ξ := by sorry
