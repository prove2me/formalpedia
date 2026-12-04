-- Prove2me | Theorems.hex_ac.hex_3b.Thm_P2M_PositivityTheory_ThKCT_law__aa4a4ddd63de
-- name    : P2M_PositivityTheory_ThKCT_law__aa4a4ddd63de
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:33:24.469318+00:00
-- url     : https://prove2.me/theorems/ac3b7164-804a-55de-8cb4-e34f23027bd4
-- title:
--   P2 M Positivity Theory Th KCT law  aa4a4ddd63de: P2 M Positivity Theory Th KCT law  aa4a4ddd63de
-- statement:
--   The P2 M Positivity Theory Th KCT law  aa4a4ddd63de construction uses the P2 M Positivity Theory Th KCT law  aa4a4ddd63de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Leaves.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Leaves.lean#L15-L16

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_7f.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_Leaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_ThKCT_law__aa4a4ddd63de {n d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {χ χ' : Chr F E} {x y : ℝ} {T : UA σ W.J → ℂ}
    (_n : n = n) (h : HasLaw W₁ H' χ x T) (e1 : χ = χ') (e2 : x = y) : HasLaw W₁ H' χ' y T := by sorry

alias «PositivityTheory».«ThKCT».«lawα» := P2M_PositivityTheory_ThKCT_law__aa4a4ddd63de
