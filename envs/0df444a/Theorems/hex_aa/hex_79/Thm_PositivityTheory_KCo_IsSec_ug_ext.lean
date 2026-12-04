-- Prove2me | Theorems.hex_aa.hex_79.Thm_PositivityTheory_KCo_IsSec_ug_ext
-- name    : PositivityTheory.KCo.IsSec.ug_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:36.532053+00:00
-- url     : https://prove2.me/theorems/aa7924d5-fd1e-5ca9-9265-e180ceb3c23a
-- title:
--   Is Sec: ug ext
-- statement:
--   The Is Sec construction uses the ug ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L151-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L151-L162

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
open PositivityTheory.KCo.IsSec
variable (h : IsSec σ t sec)
include h
variable [Fintype β] [DecidableEq β]

theorem PositivityTheory.KCo.IsSec.ug_ext {J : Matrix β β (AE F E)} (hu : IsUnit (J.map (piW t))) {g g' : UG (cA σ) J}
    (ha : At (evFin F v) (((g : GL β (AE F E)) : Matrix β β (AE F E)) - 1))
    (ha' : At (evFin F v) (((g' : GL β (AE F E)) : Matrix β β (AE F E)) - 1))
    (e : ((g : GL β (AE F E)) : Matrix β β (AE F E)).map (piW t) = ((g' : GL β (AE F E)) : Matrix β β (AE F E)).map (piW t)) :
    g = g' := by sorry
