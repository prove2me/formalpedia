-- Prove2me | Theorems.hex_bc.hex_e8.Thm_Young_Hybrid_sum_r_eq_tsum
-- name    : Young.Hybrid.sum_r_eq_tsum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:43.484873+00:00
-- url     : https://prove2.me/theorems/bce8eb8f-7cfb-5a2a-9d46-775266b438f3
-- title:
--   The sum over r1 = cs as a Z_{c, KM} series with the dual weight
-- statement:
--   **The sum over $r_1 = cs$ as a $Z_{c, KM}$ series with the dual weight.** For $r_0$ $K$-smooth, $(c, KM) = 1$ and $B \ge  4D/(kQ)$, with $a = D/(k r_0 c Q)$: $\sum _{r : r_K = r_0, c \mid  r', (r', M) = 1} W(r)/\varphi (r') = (Qk/(4a))/\varphi (c) \sum _s zCoef_{c,KM}(s) w^♯(s/(2a))$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyPrim`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyPrim.lean#L89-L211

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset ArithmeticFunction
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_r_eq_tsum (w : YWeight) {Q D : ℝ} (hQ : 0 < Q) (hD : 0 < D) {k K M r₀ c B : ℕ}
    (hk : k ≠ 0) (hr₀0 : r₀ ≠ 0) (hr₀ : ∀ p, p.Prime → p ∣ r₀ → p ∣ K) (hc0 : c ≠ 0)
    (hcd : Nat.Coprime c (K * M)) (hB : 4 * D / (k * Q) ≤ B) :
    ∑ r ∈ Icc 1 B, (if kPart r K = r₀ ∧ c ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
        wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹ else 0) =
      ((Q * k / (4 * (D / (k * r₀ * c * Q))) : ℝ) : ℂ) / (c.totient : ℂ) *
        ∑' s : ℕ, zCoef c (K * M) s * (wDual w).w (s / (2 * (D / (k * r₀ * c * Q)))) := by sorry
