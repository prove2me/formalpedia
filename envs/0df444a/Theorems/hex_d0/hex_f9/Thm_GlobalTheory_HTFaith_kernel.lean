-- Prove2me | Theorems.hex_d0.hex_f9.Thm_GlobalTheory_HTFaith_kernel
-- name    : GlobalTheory.HTFaith.kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:57.210333+00:00
-- url     : https://prove2.me/theorems/d0f9a23b-de20-5ad5-a7d2-4ffe2ddfcc52
-- title:
--   HTFaith: kernel
-- statement:
--   The HTFaith construction uses the kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderFaithfulLattice.lean#L29-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderFaithfulLattice.lean#L29-L56

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTFaith

theorem GlobalTheory.HTFaith.kernel (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module.Free ℤ M] (x : M)
    (z : M ⊗[ℤ] ℤ_[p]) (h : x ⊗ₜ 1 = (p : ℤ) • z) : ∃ u : M, x = (p : ℤ) • u := by sorry
