-- Prove2me | Theorems.hex_a6.hex_7a.Thm_P2M_Formalism_GM_FrozenVariableComponents_coeff__Xlast_pow_mul_monomial_6ca4897b8fd3
-- name    : P2M_Formalism_GM_FrozenVariableComponents_coeff__Xlast_pow_mul_monomial_6ca4897b8fd3
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:13:59.66958+00:00
-- url     : https://prove2.me/theorems/a67ada9b-66cc-41af-93b2-0cf11f2f826a
-- title:
--   P2 M Formalism GM Frozen Variable Components coeff  Xlast pow mul monomial 6ca4897b8fd3: P2 M Formalism GM Frozen Variable Components coeff  Xlast pow mul monomial 6ca4897b8fd3
-- statement:
--   The P2 M Formalism GM Frozen Variable Components coeff  Xlast pow mul monomial 6ca4897b8fd3 construction uses the P2 M Formalism GM Frozen Variable Components coeff  Xlast pow mul monomial 6ca4897b8fd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FreezeY.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FreezeY.lean#L191-L196

import Definitions.hex_a2.hex_6e.Def_Formalism_MahlerMeasure_IsFrozenInv
import Definitions.hex_1f.hex_2f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset
variable {K : Type*} [CommRing K] {N r : ℕ}

theorem P2M_Formalism_GM_FrozenVariableComponents_coeff__Xlast_pow_mul_monomial_6ca4897b8fd3 (b : Fin r →₀ ℕ) (ρ : Fin r) (k : ℕ) (m : Fin (N + 1) × Fin r →₀ ℕ)
    (a : K) :
    coeffη b (X (Fin.last N, ρ) ^ k * monomial m a) =
      if etaPart m + Finsupp.single ρ k = b then monomial (llPart m) a else 0 := by sorry

alias «Formalism».«GM».«FrozenVariableComponents».«coeffη_Xlast_pow_mul_monomial» := P2M_Formalism_GM_FrozenVariableComponents_coeff__Xlast_pow_mul_monomial_6ca4897b8fd3
