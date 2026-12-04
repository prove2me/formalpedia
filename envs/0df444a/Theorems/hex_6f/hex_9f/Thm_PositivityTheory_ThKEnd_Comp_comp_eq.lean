-- Prove2me | Theorems.hex_6f.hex_9f.Thm_PositivityTheory_ThKEnd_Comp_comp_eq
-- name    : PositivityTheory.ThKEnd.Comp.comp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:33:02.419273+00:00
-- url     : https://prove2.me/theorems/6f9f3610-d693-584c-bb20-0b128bf4c74a
-- title:
--   Comp: comp eq
-- statement:
--   The Comp construction uses the comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/AlphaZeroOf.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/AlphaZeroOf.lean#L33-L43

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_c2.hex_e5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_AlphaZeroOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKCT PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKEst
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁} {i₀ i₁ : ℕ}

theorem PositivityTheory.ThKEnd.Comp.comp_eq (hI : ThKEnd.Iwa) (hC : CTBasic) (hA : IAut) (hU : UnipEx) (hT : IsTriple B G X om om')
    (hH : H'.IsAdapted σ B G.W W₁ i₀ i₁) {Φ Φ'} (hΦ : Φ ∈ PolData B G.M) (hΦ' : Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)
    {xa xb ya yb fa fb} (h1 : Split2 W₁ H' X (G.M.I om Φ) xa xb) (h2 : Split2 W₁ H' X (G.M'.I om' Φ') ya yb)
    (h : Split2 W₁ H' X (G.M.I om Φ - G.M'.I om' Φ') fa fb) : fa = xa - ya ∧ fb = xb - yb := by sorry
