-- Prove2me | Theorems.hex_51.hex_3d.Thm_GlobalTheory_WeilPhi_weil_mul_swap
-- name    : GlobalTheory.WeilPhi.weil_mul_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:29.698149+00:00
-- url     : https://prove2.me/theorems/513dc643-6005-561c-a353-a11da52ab930
-- title:
--   Weil Phi: weil mul swap
-- statement:
--   The Weil Phi construction uses the weil mul swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizationTorsionTower.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizationTorsionTower.lean#L166-L172

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationTorsionTower
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.WeilPhi
open scoped NNReal
attribute [local instance] Over.cartesianMonoidalCategory
variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {A : Out.PolAV (Sp C)} {k : ℕ}

theorem GlobalTheory.WeilPhi.weil_mul_swap (hk : 1 ≤ k) {x y : Pts A.A} (hx : x ^ k = 1) (hy : y ^ k = 1) :
    weil A k x y * weil A k y x = 1 := by sorry
