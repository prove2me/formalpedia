-- Prove2me | Theorems.hex_7a.hex_65.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_absE_inf
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.absE_inf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:42:15.749532+00:00
-- url     : https://prove2.me/theorems/7a653d2e-0081-5f77-883d-060735c09275
-- title:
--   Cayley Transform Darboux: abs E inf
-- statement:
--   The Cayley Transform Darboux construction uses the abs E inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ExistsTorus.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ExistsTorus.lean#L82-L97

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.CMAdele
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.absE_inf (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {t : (AE F E)ˣ} (ht : (t : AE F E) - 1 ∈ atI F E) :
    (absE F E t : ℝ) = ∏ w, ‖piInf (τ w) t‖ ^ 2 := by sorry
