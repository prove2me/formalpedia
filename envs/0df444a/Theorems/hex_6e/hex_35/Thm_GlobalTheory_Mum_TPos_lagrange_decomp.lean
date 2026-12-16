-- Prove2me | Theorems.hex_6e.hex_35.Thm_GlobalTheory_Mum_TPos_lagrange_decomp
-- name    : GlobalTheory.Mum.TPos.lagrange_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:27:02.78059+00:00
-- url     : https://prove2.me/theorems/6e35b459-43cc-5a1d-b73b-3dc9b949f167
-- title:
--   TPos: lagrange decomp
-- statement:
--   The TPos construction uses the lagrange decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenCubicalTensorPosDefFormPositive.lean#L14-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenCubicalTensorPosDefFormPositive.lean#L14-L77

import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTensorPosDefFormPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TPos
open Finset

theorem GlobalTheory.Mum.TPos.lagrange_decomp : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), (∀ i j, A i j = A j i) →
    (∀ v : Fin r → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (A i j : ℚ) * v j) →
    ∃ N : ℕ, 0 < N ∧ ∃ (k : ℕ) (n : Fin k → ℕ) (m : Fin k → Fin r → ℤ),
      ∀ i j, (N : ℤ) * A i j = ∑ l, (n l : ℤ) * m l i * m l j := by sorry
