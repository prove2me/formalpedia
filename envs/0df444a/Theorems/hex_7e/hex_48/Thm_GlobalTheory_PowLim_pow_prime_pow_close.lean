-- Prove2me | Theorems.hex_7e.hex_48.Thm_GlobalTheory_PowLim_pow_prime_pow_close
-- name    : GlobalTheory.PowLim.pow_prime_pow_close
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:13.358975+00:00
-- url     : https://prove2.me/theorems/7e488299-bf31-5e82-96b7-a86fcc554f9b
-- title:
--   Pow Lim: pow prime pow close
-- statement:
--   The Pow Lim construction uses the pow prime pow close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationPowPrimePowSubGe.lean#L52-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationPowPrimePowSubGe.lean#L52-L82

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_fc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationPowPrimePowSubGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
open GlobalTheory GlobalTheory.PowLim

theorem GlobalTheory.PowLim.pow_prime_pow_close : ∀ (C : Type) [Field C] (v : AddValuation C (WithTop ℝ)) (p : ℕ), p.Prime → v (p : C) = 1 → ∀ x y : C, IsIntV v x → IsIntV v y → 0 < v (x - y) → ∀ r : ℝ, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → (r : WithTop ℝ) ≤ v (x ^ p ^ N - y ^ p ^ N) := by sorry
