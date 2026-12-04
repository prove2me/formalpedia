-- Prove2me | Theorems.hex_4b.hex_ba.Thm_GlobalTheory_ShortMove_exists_root
-- name    : GlobalTheory.ShortMove.exists_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:29:09.584213+00:00
-- url     : https://prove2.me/theorems/4bba4055-e2fa-50aa-9a1d-ef6f739acd93
-- title:
--   Short Move: exists root
-- statement:
--   The Short Move construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelActionShortThetaSeriesRootOfUnityMul.lean#L169-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelActionShortThetaSeriesRootOfUnityMul.lean#L169-L229

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormPlus
import Definitions.hex_b1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiesOverFramedOfSquareLevelMovesStatement
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsConjLevelMapByLevelMovesStatement
import Definitions.hex_ca.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelCoverDatumSimilitudeAdjointTransportStatement
import Definitions.hex_29.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameFreeFiniteOrderRuleConstPeriodSpaceStatement
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAdelicElementOfMarkedComponentLatticeStatement
import Definitions.hex_4c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAdelicUnitaryOfLatticeIsometriesStatement
import Definitions.hex_1d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarkedLatticeIsometryDoubleCosetMoveStatement
import Definitions.hex_0b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCompletedIsometryInducingHalfLevelAutomorpStatement
import Definitions.hex_52.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPointsStatement
import Definitions.hex_82.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePointsStatement
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_e9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelAutomorphismPeriodFamily
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComplexFrobeniusPoints
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ComponentAttainedAtBaseFrame
import Definitions.hex_46.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LiftDatumAlternatingFormSignEqOneStatement
import Definitions.hex_fe.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComponentEqOfMatchedLatticesMarkings
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoverMulShortThetaSeriesIndepOfFramedLift
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValTotOfPinned
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_69.Thm_GlobalTheory_TorsCoord_exists_root
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_TwistTranslate_exists_root
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortMove
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct

theorem GlobalTheory.ShortMove.exists_root {D : D7} (T : Full D) (hT : LawsFull T) {j : ℕ} (hj : InR D j)
    (hxi : ∀ γ ∈ GQ (T.V j T.σ₀), T.xi (Matrix.GeneralLinearGroup.det (finHom (T.V j T.σ₀) γ)) = 1)
    {n : ℕ} (hn : D.R.r ≤ n) (s : Sim (T.Q.Dw j)) (hs : ∀ n, s.ν n = 1)
    (ρ : (T.dδ j n).Xo₂.X ≅ (T.dδ j n).Xo₂.X) (hρ : (T.dδ j n).Xo₂.LevAut s ρ) :
    ∃ u : 𝓞 T.Q.c.F, (u : T.Q.c.F) ≠ 0 ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (T.dδ j n).c₂.F K]
      (y y' : FrPt (T.dδ j n).Xo₂ (T.dδ j n).c₂ K), y'.x = y.x ≫ ρ.hom →
      evR _ _ (T.dδ j n).cδ y' = algebraMap (T.dδ j n).c₂.F K ((T.dδ j n).eF u) * evR _ _ (T.dδ j n).cδ y := by sorry
