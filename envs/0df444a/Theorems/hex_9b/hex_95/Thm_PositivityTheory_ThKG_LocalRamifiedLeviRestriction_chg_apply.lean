-- Prove2me | Theorems.hex_9b.hex_95.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_chg_apply
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.chg_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:13.255962+00:00
-- url     : https://prove2.me/theorems/9b95f17b-b9a7-5ae1-9a88-9f5b3b5eb609
-- title:
--   Local Ramified Levi Restriction: chg apply
-- statement:
--   The Local Ramified Levi Restriction construction uses the chg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ChgApply.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ChgApply.lean#L35-L36

import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ChgApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.chg_apply {Z : Type} (P : GL (Fin n) k) (Q : GL (Fin d) k) (s : ℂ) (ι : (Z → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) k → ℂ))
    (φ : Z → ℂ) (Y : Matrix (Fin n) (Fin d) k) : chg P Q s ι φ Y = s * ι φ (P.1 * Y * Q.1) := by sorry
