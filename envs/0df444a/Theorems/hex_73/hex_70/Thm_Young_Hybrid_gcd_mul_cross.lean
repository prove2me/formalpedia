-- Prove2me | Theorems.hex_73.hex_70.Thm_Young_Hybrid_gcd_mul_cross
-- name    : Young.Hybrid.gcd_mul_cross
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:16.801656+00:00
-- url     : https://prove2.me/theorems/73709add-76ce-58b0-8212-8609f349ad9c
-- title:
--   gcd of cross products of coprime pairs
-- statement:
--   **Lemma A.** For coprime pairs $(a_1, b_1)$ and $(a_2, b_2)$, $gcd(a_1b_2, a_2b_1) = gcd(a_1, a_2) \cdot  gcd(b_1, b_2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GcdParam`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/GcdParam.lean#L27-L56

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Young
open Young.Hybrid

theorem Young.Hybrid.gcd_mul_cross {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hb₂ : b₂ ≠ 0) (h₁ : a₁.Coprime b₁) (h₂ : a₂.Coprime b₂) :
    Nat.gcd (a₁ * b₂) (a₂ * b₁) = Nat.gcd a₁ a₂ * Nat.gcd b₁ b₂ := by sorry
