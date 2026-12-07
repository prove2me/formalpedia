-- Prove2me | Theorems.hex_a1.hex_45.Thm_GlobalTheory_SiegelWeilMiddle_Model_conclusion_of_aniso
-- name    : GlobalTheory.SiegelWeilMiddle.Model.conclusion_of_aniso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:43:35.873579+00:00
-- url     : https://prove2.me/theorems/a1452ca3-47ea-5ef7-b47d-23f639160479
-- title:
--   Model: conclusion of aniso
-- statement:
--   The Model construction uses the conclusion of aniso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/AllHypothesesInhabited.lean#L83-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/AllHypothesesInhabited.lean#L83-L92

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCartanInvolutionCommuteMaximalCompact
import Definitions.hex_d0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicMajorantFrameForCartanInvolutions
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ef.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundedCommutantVacua
import Definitions.hex_09.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AllHypothesesInhabited_2cb8bcb89ae81f05
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero GlobalTheory.ThetaMean GlobalTheory.SiegelFormula.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelWeilMiddle GlobalTheory.SiegelWeilMiddle.Model
variable {D : D7}

theorem GlobalTheory.SiegelWeilMiddle.Model.conclusion_of_aniso (H : GlobalTheory.Published.SiegelWeilAnisotropicUnitary) {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D}
    (h1 : A.rank < B.rank) (h2 : B.rank ≤ 2 * A.rank) (hB : IsAniso B) {χ ω f}
    (hω : IsWeilDatumO ψ (dblSp A) B 1 χ ω) {a : GL (Fin A.rank) (AE D)} (ha : IsMaj A a)
    (hI : HasIwasawa D.sp.cm.sig (dblSp A).gram (Khat A a)) {μ : Measure (WO A B)} {𝓨 : Set (WO A B)}
    (hμ : IsCovolOne (ratL B A) μ 𝓨) (ν : Measure (GA D B)) [ν.IsHaarMeasure]
    (hf : IsThetaFunO ψ (dblSp A) B f) (hK : IsKFinVec ω (Khat A a) f) :
    Eis.EisValueAt A (flat A a (swSec A B ω μ 𝓨 f) (sZero A B)) (sZero A B) (thetaMean ω ν f) := by sorry
