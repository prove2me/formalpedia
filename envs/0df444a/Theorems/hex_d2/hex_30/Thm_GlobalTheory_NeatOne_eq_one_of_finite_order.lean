-- Prove2me | Theorems.hex_d2.hex_30.Thm_GlobalTheory_NeatOne_eq_one_of_finite_order
-- name    : GlobalTheory.NeatOne.eq_one_of_finite_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:12.419488+00:00
-- url     : https://prove2.me/theorems/d2303bcd-1538-5389-9786-0491dce0dafb
-- title:
--   Neat One: eq one of finite order
-- statement:
--   The Neat One construction uses the eq one of finite order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemSmulTopOfLevel.lean#L115-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemSmulTopOfLevel.lean#L115-L137

import Mathlib
import Definitions.hex_e9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemSmulTopOfNeatLevel
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeActionFramedPointsOfUnipotentModTwoPrimes
import Definitions.hex_86.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemSmulTopOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.NeatOne
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

theorem GlobalTheory.NeatOne.eq_one_of_finite_order [IsDomain R] [IsNoetherianRing R] [Module.Finite R M]
    [Module.IsTorsionFree R M] (I : Ideal R) (hI : I ≠ ⊤) {g r : ℕ} (hg : g.Prime) (hg0 : (g : R) ≠ 0) (hgI : (g : R) ∈ I)
    (hr : r + 1 < g) (s : R) (hs1 : 1 - s ∈ I) (hs : ∀ a ∈ I, (g : R) ∣ s * a) (α : Module.End R M) {m : ℕ} (hm : 0 < m)
    (hα : α ^ m = 1) (h : ∀ x, ((α - 1) ^ r) x ∈ I • (⊤ : Submodule R M)) : α = 1 := by sorry
