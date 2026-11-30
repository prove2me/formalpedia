-- Prove2me | Theorems.hex_c7.hex_98.Thm_GlobalTheory_CuspRep_Model_chiDet_notMem
-- name    : GlobalTheory.CuspRep.Model.chiDet_notMem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:26:58.992537+00:00
-- url     : https://prove2.me/theorems/c79822ca-e00d-5f3b-b02f-7794383aa4c8
-- title:
--   Model: chi Det not Mem
-- statement:
--   The Model construction uses the chi Det not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SubsingletonRankZero.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SubsingletonRankZero.lean#L93-L96

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr.CharModel
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.Model.chiDet_notMem (ha : 2 ≤ a) (π : CuspSub E a) (χ : HChar E) : mulChi a χ (oneFn E a) ∉ π.V := by sorry
