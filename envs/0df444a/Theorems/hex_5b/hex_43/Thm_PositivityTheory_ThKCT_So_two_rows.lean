-- Prove2me | Theorems.hex_5b.hex_43.Thm_PositivityTheory_ThKCT_So_two_rows
-- name    : PositivityTheory.ThKCT.So.two_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:33:37.483093+00:00
-- url     : https://prove2.me/theorems/5b433947-eeb3-5d5c-a5ac-4a2da2a9d8f8
-- title:
--   So: two rows
-- statement:
--   The So construction uses the two rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FormSwapZero.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FormSwapZero.lean#L13-L27

import Definitions.hex_4d.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_SoKill
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_8a.hex_ee.Def_Development_WeilBound_ThetaLifts_SmallCones_FormSwapZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open Filter Topology NumberField IsDedekindDomain Matrix GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  GlobalTheory.CompanionTheory.Ar.RT.Move GlobalTheory.LatVac PositivityTheory.KCo GlobalTheory.ThK
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField Classical.propDecidable

theorem PositivityTheory.ThKCT.So.two_rows {k : Type} [Field k] {n d : ℕ} (C : Matrix (Fin n) (Fin d) k) (x y : Fin n → k) (w : Fin d → k)
    (hx : x ≠ 0) (hi : ∀ a b : k, a • x + b • y = 0 → b = 0)
    (hs : ∀ j, ∃ (b : k) (z : Fin d → k), x ⬝ᵥ C *ᵥ z = 0 ∧ y ⬝ᵥ C *ᵥ z = 0 ∧ Pi.single j 1 = z + b • w) :
    ∃ p, p ≠ 0 ∧ p ᵥ* C = 0 := by sorry
