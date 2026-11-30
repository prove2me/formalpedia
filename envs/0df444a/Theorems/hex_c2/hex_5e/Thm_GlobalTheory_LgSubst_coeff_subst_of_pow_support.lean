-- Prove2me | Theorems.hex_c2.hex_5e.Thm_GlobalTheory_LgSubst_coeff_subst_of_pow_support
-- name    : GlobalTheory.LgSubst.coeff_subst_of_pow_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:44:07.181818+00:00
-- url     : https://prove2.me/theorems/c25ecaf5-25c9-4d52-b437-d8376cd7d246
-- title:
--   Lg Subst: coeff subst of pow support
-- statement:
--   The Lg Subst construction uses the coeff subst of pow support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowEqZeroOfDegreeLt.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowEqZeroOfDegreeLt.lean#L16-L40

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowEqZeroOfDegreeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh
open GlobalTheory GlobalTheory.LgSubst

theorem GlobalTheory.LgSubst.coeff_subst_of_pow_support {M : ℕ} {C : Type} [Field C] (p : ℕ) (hp : 2 ≤ p)
    (L : PowerSeries C) (hL : ∀ m, (∀ n, m ≠ p ^ n) → PowerSeries.coeff m L = 0)
    (s : MvPowerSeries (Fin M) C) (hs : constantCoeff s = 0) (α : Fin M →₀ ℕ) :
    coeff α (PowerSeries.subst s L) =
      ∑ n ∈ Finset.range (α.degree + 1), PowerSeries.coeff (p ^ n) L * coeff α (s ^ (p ^ n)) := by sorry
