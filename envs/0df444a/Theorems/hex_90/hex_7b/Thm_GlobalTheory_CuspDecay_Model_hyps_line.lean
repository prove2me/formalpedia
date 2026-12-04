-- Prove2me | Theorems.hex_90.hex_7b.Thm_GlobalTheory_CuspDecay_Model_hyps_line
-- name    : GlobalTheory.CuspDecay.Model.hyps_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:56:55.2796+00:00
-- url     : https://prove2.me/theorems/907bad97-91db-5871-8da8-31dadacaab9c
-- title:
--   Model: hyps line
-- statement:
--   The Model construction uses the hyps line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/NotIsCuspFunOnePlane.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/NotIsCuspFunOnePlane.lean#L60-L64

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_9f.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsCuspFunOnePlane_54a59303c9798c82
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay GlobalTheory.CuspDecay.Model
variable {D : D7}

theorem GlobalTheory.CuspDecay.Model.hyps_line (D : D7) : ∃ θ, IsInfFam (D := D) θ ∧ ∃ e, IsExpFam θ (line D) e ∧ IsAutFun (line D) (fun _ => 1) ∧
    IsSmoothInf (line D) e (fun _ => 1) ∧ IsUnifModerate θ (line D) e (fun _ => 1) ∧ IsCuspFun (line D) fun _ => 1 := by sorry
