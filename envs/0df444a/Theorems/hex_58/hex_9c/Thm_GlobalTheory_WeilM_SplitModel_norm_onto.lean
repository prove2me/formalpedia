-- Prove2me | Theorems.hex_58.hex_9c.Thm_GlobalTheory_WeilM_SplitModel_norm_onto
-- name    : GlobalTheory.WeilM.SplitModel.norm_onto
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:46:43.168056+00:00
-- url     : https://prove2.me/theorems/589c0ec9-8dc0-5773-a05b-3d1841376cdb
-- title:
--   Split Model: norm onto
-- statement:
--   The Split Model construction uses the norm onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L306-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L306-L312

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Invertible (2 : K)]
variable [Fintype K]
variable [TopologicalSpace K] [DiscreteTopology K] [IsTopologicalRing K]
omit [Invertible (2 : K)] [Fintype K] [TopologicalSpace K] [DiscreteTopology K] [IsTopologicalRing K]

theorem GlobalTheory.WeilM.SplitModel.norm_onto (a : Kˣ) : a ∈ (⊥ : Subgroup Kˣ) ⊔ (Units.map (Algebra.norm K : K × K →* K)).range := by sorry
