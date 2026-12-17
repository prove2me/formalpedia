-- Prove2me | Theorems.hex_93.hex_59.Thm_Young_Hybrid_coprime_outer_R_prime
-- name    : Young.Hybrid.coprime_outer_R_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:32.215908+00:00
-- url     : https://prove2.me/theorems/9359e7d1-64da-5203-bebd-ea9a4821ad43
-- title:
--   Lemma coprime_outer_R_prime (module PairDecomp)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem coprime_outer_R' (q₁ q₂ : ℕ) : Nat.Coprime (qP q₂ q₁ * qM q₂ q₁) (qR q₁ q₂)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.sum_pairs_lemma411`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairDecomp`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairDecomp.lean#L43-L48

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset DirichletCharacter
open Young
open Young.Hybrid

theorem Young.Hybrid.coprime_outer_R_prime (q₁ q₂ : ℕ) : Nat.Coprime (qP q₂ q₁ * qM q₂ q₁) (qR q₁ q₂) := by sorry
