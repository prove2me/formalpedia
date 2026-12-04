-- Prove2me | Theorems.hex_4f.hex_61.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_map
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:27:50.317152+00:00
-- url     : https://prove2.me/theorems/4f61054a-45c6-5c11-8ccf-cbc99ffea43f
-- title:
--   At: kd map
-- statement:
--   The At construction uses the kd map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L41-L42

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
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
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_map {M N : Type} [AddCommGroup M] [Module (AF F) M] [AddCommGroup N] [Module (AF F) N] (f : M →ₗ[AF F] N) {z : M}
    (h : At (evFin F v) z) : At (evFin F v) (f z) := by sorry
