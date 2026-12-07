-- Prove2me | Theorems.hex_5b.hex_a2.Thm_P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_usage__26ce14946fc2
-- name    : P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_usage__26ce14946fc2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:00:24.314531+00:00
-- url     : https://prove2.me/theorems/5ba28ea4-b445-5f1d-8ef8-41d7ab0495ce
-- title:
--   P2 M Positivity Theory Th KG Local Ramified Levi Restriction usage  26ce14946fc2: P2 M Positivity Theory Th KG Local Ramified Levi Restriction usage  26ce14946fc2
-- statement:
--   The P2 M Positivity Theory Th KG Local Ramified Levi Restriction usage  26ce14946fc2 construction uses the P2 M Positivity Theory Th KG Local Ramified Levi Restriction usage  26ce14946fc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/AtSingle.lean#L221-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/AtSingle.lean#L221-L223

import Definitions.hex_06.hex_2f.Def_Development_WeilBound_ThetaLifts_LocalTheory_IsArchimedeanLocalEquivariantMap
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ChgApply
import Definitions.hex_57.hex_15.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitCharacterFacts
import Definitions.hex_8f.hex_24.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_AtSingle
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix GlobalTheory.ThK
open PositivityTheory.KCo PositivityTheory.ThK PositivityTheory.ThK.SplitAsm ValuativeRel
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
  (e : Fin d₁ ⊕ Bool ≃ Fin d)
variable {e}

theorem P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_usage__26ce14946fc2 {k : Type} [Field k] (g : Matrix (Fin d₁) (Fin d₁) k) (x y : k) : (bl e g x y).det = g.det * (x * y) := by sorry

alias «PositivityTheory».«ThKG».«LocalRamifiedLeviRestriction».«usage₄» := P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_usage__26ce14946fc2
