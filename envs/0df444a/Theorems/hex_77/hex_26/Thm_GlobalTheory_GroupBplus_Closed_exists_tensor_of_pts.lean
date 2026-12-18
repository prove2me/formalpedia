-- Prove2me | Theorems.hex_77.hex_26.Thm_GlobalTheory_GroupBplus_Closed_exists_tensor_of_pts
-- name    : GlobalTheory.GroupBplus.Closed.exists_tensor_of_pts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:39:57.873112+00:00
-- url     : https://prove2.me/theorems/7726631e-a4bb-515d-88d5-bfe86009f498
-- title:
--   Closed: exists tensor of pts
-- statement:
--   The Closed construction uses the exists tensor of pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizationWeilPairingEq.lean#L46-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizationWeilPairingEq.lean#L46-L71

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationTorsionTower
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationWeilPairingEq
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped TensorProduct
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed

theorem GlobalTheory.GroupBplus.Closed.exists_tensor_of_pts {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {A : Type} [CommRing A]
    [HopfAlgebra k A] [Module.Finite k A] (F : (A →ₐ[k] k) → (A →ₐ[k] k) → k) :
    ∃ u : A ⊗[k] A, ∀ y x, WeilPhi.ev y x u = F y x := by sorry
