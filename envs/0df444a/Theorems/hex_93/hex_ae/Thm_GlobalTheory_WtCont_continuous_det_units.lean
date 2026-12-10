-- Prove2me | Theorems.hex_93.hex_ae.Thm_GlobalTheory_WtCont_continuous_det_units
-- name    : GlobalTheory.WtCont.continuous_det_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:03:24.036208+00:00
-- url     : https://prove2.me/theorems/93ae340a-7e4a-5f7d-b7ac-8972f01536cf
-- title:
--   Wt Cont: continuous det units
-- statement:
--   The Wt Cont construction uses the continuous det units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightModuleFiniteContinuous.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightModuleFiniteContinuous.lean#L51-L59

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_2a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfColW
import Definitions.hex_a7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleFiniteContinuous
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.WtCont

theorem GlobalTheory.WtCont.continuous_det_units (n : ℕ) : Continuous (Matrix.GeneralLinearGroup.det : GL (Fin n) ℂ → ℂˣ) := by sorry
