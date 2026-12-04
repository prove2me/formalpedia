-- Prove2me | Theorems.hex_6c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_mul_right
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_mul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:27:40.645246+00:00
-- url     : https://prove2.me/theorems/6c1b4157-f00f-5cea-8681-4aabe33f3508
-- title:
--   At: kd mul right
-- statement:
--   The At construction uses the kd mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L55-L56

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β γ : Type}

theorem GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_mul_right [Fintype β] {z : Matrix α β (AE F E)} (h : At (evFin F v) z) (m : Matrix β γ (AE F E)) :
    At (evFin F v) (z * m) := by sorry
