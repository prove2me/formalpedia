-- Prove2me | Theorems.hex_52.hex_01.Thm_GlobalTheory_PieriBound_bound_cast
-- name    : GlobalTheory.PieriBound.bound_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:12.610136+00:00
-- url     : https://prove2.me/theorems/5201f637-e65c-50c1-b6ea-913f05db448d
-- title:
--   Pieri Bound: bound cast
-- statement:
--   The Pieri Bound construction uses the bound cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LoweringBound.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LoweringBound.lean#L12-L41

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_cd.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGapsStatement
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_a7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LoweringBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.PieriBound

theorem GlobalTheory.PieriBound.bound_cast (k M n : ℕ) (hn : n = k + M) (lam mu : Fin n → ℝ) (u : ℕ → ℝ) (b bv ga q0 : ℝ) (s : Fin n)
    (hk : 1 ≤ k) (hM : 1 ≤ M) (h1 : StrictAnti lam) (h2 : ∀ a c, ∃ z : ℤ, lam a - lam c = (z : ℝ))
    (h3 : ∀ a, ∀ i ∈ Icc 1 k, ∃ m : ℤ, lam a - u i = (m : ℝ) + 1 / 2)
    (h4 : ∀ a : Fin n, a.val < k → lam a < u (a.val + 1))
    (h5 : ∀ a : Fin n, a.val + 1 < k → u (a.val + 2) < lam a)
    (h6 : ∀ a : Fin n, a.val + 1 < k → 0 ≤ lam a ∧ lam a ≤ bv / 8)
    (h7 : ∀ a : Fin n, k ≤ a.val + 1 → -2 * bv ≤ lam a ∧ lam a ≤ -bv)
    (h8 : ∀ a, |lam a| ≤ b) (h9 : ∀ i ∈ Icc 1 k, |u i| ≤ b)
    (h10 : ∀ a c : Fin n, a < c → c.val + 1 < k → ga ≤ lam a - lam c) (h11 : 4 ≤ ga)
    (h12 : ∀ a, ∃ z : ℤ, mu a - lam a = (z : ℝ)) (h13 : StrictAnti mu)
    (h14 : ∑ a, |mu a - lam a| ≤ q0) (h15 : q0 ≤ ga / 8) (h16 : q0 ≤ bv / 4) (h17 : q0 ≤ b)
    (h18 : ∀ s', s' ≠ s → mu s - 1 ≠ mu s') :
    (∏ i ∈ Icc 1 k, |mu s - 1 / 2 - u i|) / ∏ s' ∈ univ.erase s, |mu s - 1 - mu s'| ≤
      if (s : ℕ) + 1 < k then 64 * Real.exp 1 * Real.sqrt k * b ^ 3 else 16 * Real.exp 1 * b ^ 2 := by sorry
