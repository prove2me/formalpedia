-- Prove2me | Theorems.hex_67.hex_94.Thm_GlobalTheory_FourierInv_points_facts
-- name    : GlobalTheory.FourierInv.points_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:36:52.157667+00:00
-- url     : https://prove2.me/theorems/679476ba-709a-5086-881d-88341b7ac960
-- title:
--   Fourier Inv: points facts
-- statement:
--   The Fourier Inv construction uses the points facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean#L141-L147

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_85.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementCartierDualTrace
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FourierInv
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {H : Type} [CommRing H] [HopfAlgebra K H]
  [IsCocomm K H] [FiniteDimensional K H]

theorem GlobalTheory.FourierInv.points_facts : Finite (H →ₐ[K] K) ∧ (∀ a : H, (∀ m : H →ₐ[K] K, m a = 0) → a = 0) ∧
    Module.finrank K H = Nat.card (H →ₐ[K] K) := by sorry
