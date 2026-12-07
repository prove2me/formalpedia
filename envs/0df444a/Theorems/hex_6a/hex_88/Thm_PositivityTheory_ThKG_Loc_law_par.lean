-- Prove2me | Theorems.hex_6a.hex_88.Thm_PositivityTheory_ThKG_Loc_law_par
-- name    : PositivityTheory.ThKG.Loc.law_par
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:42:47.685361+00:00
-- url     : https://prove2.me/theorems/6a887ce9-fac2-58b1-a360-5d5adb49523a
-- title:
--   Loc: law par
-- statement:
--   The Loc construction uses the law par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UatClosure.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UatClosure.lean#L67-L74

import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}

theorem PositivityTheory.ThKG.Loc.law_par {χ : Chr F E} {z : ℝ} {T : UA σ W.J → ℂ} (hl : HasLaw W₁ H' χ z T)
    (hi : ∀ u ∈ unip σ W H', ∀ h, T (u * h) = T h)
    {t} {h₁ h' : UA σ W₁.J} {m u m' l : UA σ W.J} (a : IsLevi H' t h₁ m) (hu : u ∈ unip σ W H') (b : IsLevi H' 1 h' m') (c : IsLevi H' 1 (h' * h₁) l) :
    T (m' * (u * m)) = (χ t : ℂ) * (((absE F E t : ℝ) ^ z : ℝ) : ℂ) * T l := by sorry
