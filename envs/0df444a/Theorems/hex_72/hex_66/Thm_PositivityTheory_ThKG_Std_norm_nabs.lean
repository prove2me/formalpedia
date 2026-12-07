-- Prove2me | Theorems.hex_72.hex_66.Thm_PositivityTheory_ThKG_Std_norm_nabs
-- name    : PositivityTheory.ThKG.Std.norm_nabs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:31:47.86784+00:00
-- url     : https://prove2.me/theorems/72665577-2963-5dbf-8f0e-32024c34c804
-- title:
--   Std: norm nabs
-- statement:
--   The Std construction uses the norm nabs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ValIffNorm.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ValIffNorm.lean#L27-L30

import Definitions.hex_52.hex_fd.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_VacuumImageIntertwiner
import Definitions.hex_62.hex_33.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ValIffNorm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThKG.StdDict MeasureTheory ValuativeRel Topology
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}

theorem PositivityTheory.ThKG.Std.norm_nabs (x : (Fv F v)ˣ) : ‖(x : Fv F v)‖ = GlobalTheory.SplitWeil.nabs _ x := by sorry
