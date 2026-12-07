-- Prove2me | Theorems.hex_7c.hex_03.Thm_PositivityTheory_ThKCT_So_vacE_fin
-- name    : PositivityTheory.ThKCT.So.vacE_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:17.637496+00:00
-- url     : https://prove2.me/theorems/7c03524d-ce7e-5f1a-a05a-5ba2d5dabbdb
-- title:
--   So: vac E fin
-- statement:
--   The So construction uses the vac E fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinArch.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinArch.lean#L97-L102

import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_5b.hex_30.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinArch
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
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKOwn.KPol GlobalTheory.CompanionTheory.AgreeO.Sys.HeisD PositivityTheory.ThKG.Tow.Levi
open scoped TensorProduct Classical Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
variable (M : Model σ X W) {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.ThKCT.So.vacE_fin (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (ε : InfinitePlace F → ℤˣ) :
    FiniteDimensional ℂ (vacE M τ ε) := by sorry
