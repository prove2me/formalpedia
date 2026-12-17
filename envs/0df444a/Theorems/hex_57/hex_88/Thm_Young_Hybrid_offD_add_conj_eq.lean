-- Prove2me | Theorems.hex_57.hex_88.Thm_Young_Hybrid_offD_add_conj_eq
-- name    : Young.Hybrid.offD_add_conj_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:34.627589+00:00
-- url     : https://prove2.me/theorems/5788e808-f1a9-5e68-9987-67359c43bc05
-- title:
--   The symmetrised off-diagonal main difference as one pair sum
-- statement:
--   **The symmetrised off-diagonal main difference as one pair sum.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MainReduce`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MainReduce.lean#L195-L303

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.offD_add_conj_eq (w : YWeight) {N Q T Y : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hk : k ≠ 0) (hY : Y ≤ 2 * Q)
    (hB : ⌊2 * Q⌋₊ ≤ B) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) :
    offD w Q T N Y k B J α + conj (offD w Q T N Y k B J α) =
      (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        (RD w T Y k B (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
          Rsym w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y))) -
      ∑ x ∈ pairs N, α x * conj (α x) *
        RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
          (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
          (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x) := by sorry
