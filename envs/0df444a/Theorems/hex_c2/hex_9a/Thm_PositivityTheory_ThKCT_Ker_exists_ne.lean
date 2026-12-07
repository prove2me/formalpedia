-- Prove2me | Theorems.hex_c2.hex_9a.Thm_PositivityTheory_ThKCT_Ker_exists_ne
-- name    : PositivityTheory.ThKCT.Ker.exists_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:41.594562+00:00
-- url     : https://prove2.me/theorems/c29a9648-2480-5aaa-9b9d-4be896127490
-- title:
--   Ker: exists ne
-- statement:
--   The Ker construction uses the exists ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TwoExp.lean#L103-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TwoExp.lean#L103-L119

import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Definitions.hex_08.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_TwoExp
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
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open Matrix (vecMulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {H : Plane E n n₁} {H' : Plane E d d₁} {ε ε' : ℤ}

theorem PositivityTheory.ThKCT.Ker.exists_ne (M : Model σ X W) (hψ : IsStd B.ψ) (cc : ∀ a, σ (σ a) = a) {x v : Matrix (Fin n) (Fin d) E}
    (hv : incM F v ∈ capAB (F := F) H H') (h : hTens σ X.J W.J x v ≠ 0) :
    ∃ a : capAB (F := F) H H', B.ψ (sy σ X W (incM F x) a.1) ≠ 1 := by sorry
