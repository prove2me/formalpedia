-- Prove2me | Theorems.hex_a1.hex_08.Thm_PositivityTheory_KCo_rmL_apply
-- name    : PositivityTheory.KCo.rmL_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:44:20.957818+00:00
-- url     : https://prove2.me/theorems/a1088f73-93f0-560a-bcf3-c2394c16d269
-- title:
--   KCo: rm L apply
-- statement:
--   The KCo construction uses the rm L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdExistsInv.lean#L62-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdExistsInv.lean#L62-L62

import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Definitions.hex_db.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsEqMulApplyZero
import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {k : Type} [Field k] {α β : Type} [Fintype α] [Fintype β]
variable [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k]
variable [DecidableEq β]

theorem PositivityTheory.KCo.rmL_apply (g : GL β k) (Φ : (α × β → k) → ℂ) (y) : rmL g Φ y = Φ (ofM (toM y * g.1)) := by sorry
