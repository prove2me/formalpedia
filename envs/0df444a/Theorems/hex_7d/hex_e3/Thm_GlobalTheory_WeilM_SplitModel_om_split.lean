-- Prove2me | Theorems.hex_7d.hex_e3.Thm_GlobalTheory_WeilM_SplitModel_om_split
-- name    : GlobalTheory.WeilM.SplitModel.om_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:23:34.838918+00:00
-- url     : https://prove2.me/theorems/7de3d07e-a0fe-5ca4-a324-065416036817
-- title:
--   Split Model: om split
-- statement:
--   The Split Model construction uses the om split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L300-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L300-L302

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

theorem GlobalTheory.WeilM.SplitModel.om_split (ψ : AddChar K ℂ) (lam : Kˣ →* ℂ) (J : Matrix ι ι (K × K)) (hJ : IsHerm (sw K) J) :
    IsSplitting (sbClass K) ψ (darb J hJ) (actB (sw K)) (om lam J) := by sorry
