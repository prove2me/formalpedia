-- Prove2me | Theorems.hex_b8.hex_99.Thm_GlobalTheory_FinalJoin2_exists_full_runHolds_of_core
-- name    : GlobalTheory.FinalJoin2.exists_full_runHolds_of_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T21:03:37.560948+00:00
-- url     : https://prove2.me/theorems/b8992c3d-9151-594b-9977-6d308c08454f
-- title:
--   Final Join2: exists full run Holds of core
-- statement:
--   The Final Join2 construction uses the exists full run Holds of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFullRunHoldsOfCore.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFullRunHoldsOfCore.lean#L22-L34

import Mathlib
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTopOfCore
import Definitions.hex_59.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHoldsStatement
import Definitions.hex_bc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ParametersOkOfLawsStatement
import Definitions.hex_c0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullDataExtensionStatement
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullRunHoldsOfCore
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_8c.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarTorsionGenerators_LongNoCommonZero_full
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.FinalJoin2.exists_full_runHolds_of_core : ∃ x₀ : ℝ → ℝ → ℝ, ∀ (D : D7) (J : CoreJ D) (EX : ErrX D), LawsJ J → LawsCore J.toCore → J.Q.Canon → (∀ j, 1 ≤ (J.Q.Dw j).p + (J.Q.Dw j).q) → HalfEX J.toCore EX → OKPsi D → ∃ T : Top D, LawsP T ∧ T.toCore = J.toCore ∧ ∀ (p : ℕ) (hK : FieldOK0 D p) (P : HeightOneSpectrum (𝓞 D.host.K)), ((p : ℕ) : 𝓞 D.host.K) ∈ P.asIdeal → ∀ xi, XiOK D p xi → ∃ (dd : ∀ j n, DeltaDat (T.Q.Xo j) T.Q.c n) (TF : Full D) (hF : LawsFull TF), TF.toTop = { T with dδ := dd } ∧ TF.J = J ∧ TF.xi = xi ∧ TF.half₂ = (P.asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))) ∧ (∀ j, InR D j → GlobalTheory.FormTies.OneCover TF.toTop j ∧ ∀ n, (TF.dδ j n).pd = p) ∧ (∀ j, InR D j → ParOK TF.toTop EX p j) ∧ RunHolds x₀ hF.p hK.full.1 EX p := by sorry
