-- Prove2me | Theorems.hex_6f.hex_07.Thm_GlobalTheory_FinalJoin2_FullExt_exists_delta_xiAt_noVol
-- name    : GlobalTheory.FinalJoin2.FullExt.exists_delta_xiAt_noVol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:24.254021+00:00
-- url     : https://prove2.me/theorems/6f074ed5-dbce-5938-8e57-c334f6863051
-- title:
--   Full Ext: exists delta xi At no Vol
-- statement:
--   The Full Ext construction uses the exists delta xi At no Vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFullDataExtension.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFullDataExtension.lean#L19-L29

import Mathlib
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortGenIndepConnection
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoeffDeltaOKOfCover
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSpecialPrimeLevelCoverOfFieldConditionsStatement
import Definitions.hex_17.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LawsShortOfDeltaOK
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_ac.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSecCharVal
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullDataExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin2 GlobalTheory.FinalJoin2.FullExt

theorem GlobalTheory.FinalJoin2.FullExt.exists_delta_xiAt_noVol (D : D7) (J : CoreJ D) (hJ : LawsJ J) (hP : J.Q.Pins) (hC : J.Q.Canon) (p : ℕ) (hF : FieldOK0 D p)
    (P : HeightOneSpectrum (𝓞 D.host.K)) (hp : ((p : ℕ) : 𝓞 D.host.K) ∈ P.asIdeal) (xi : (AfE D)ˣ →* ℂˣ)
    (hxi : XiOK D p xi) (j : ℕ) (hj : InR D j) :
    ∃ e : ∀ n, DeltaDat (J.Q.Xo j) J.Q.c n, ∀ n, (∃ φ, e n = GlobalTheory.FormTies.withCoeff (e 0) φ) ∧
      DeltaOK (e n) p (P.asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))) ∧ XiAt J j (e n) xi := by sorry
