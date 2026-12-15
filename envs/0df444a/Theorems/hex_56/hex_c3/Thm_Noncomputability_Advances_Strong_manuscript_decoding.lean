-- Prove2me | Theorems.hex_56.hex_c3.Thm_Noncomputability_Advances_Strong_manuscript_decoding
-- name    : Noncomputability.Advances.Strong.manuscript_decoding
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:15:03.307158+00:00
-- url     : https://prove2.me/theorems/56c39757-6325-53b4-9221-087d914de9cd
-- title:
--   The Pauli extension and the classical strong converse exponent
-- statement:
--   For any finite-dimensional channel $N$ let $D=\lceil\log_2 d_{\rm out}(N)\rceil$. Write $h_n$ for minimum output entropy per use, $h_\infty=\inf_n h_n$, $c_n$ for optimal Holevo information per use and $C=\sup_n c_n$, all in bits.
--
--   There is a single channel transformation $N\mapsto M$ computable on real rational Choi descriptions, with output dimension $2^D$, such that
--
--   $$
--   c_n(M)=D-h_n(N)\quad(n\ge1),\qquad C(M)=D-h_\infty(N).
--   $$
--
--   For $0\le R\le D$, put $r=D-R$ and $K_n=2^{\lfloor nR\rfloor}$. Let $\omega_n(R)$ be the greatest mass of the leading $K_n$ output eigenvalues of $N^{\otimes n}$ over pure inputs, with zero padding. Write $s_n(m)$ for the optimal average decoding success on $M^{\otimes n}$ for $m$ equiprobable messages, using arbitrary joint input states and complete measurements. Write $\Lambda(R)=\sup_{n\ge1}\omega_n(R)^{1/n}$.
--
--   1. At every positive length the integers $a_n=2^{nD}/K_n$ and $m_n=\lceil2^{nr}\rceil$ satisfy $a_n K_n=2^{nD}$ and $m_n\le a_n<2m_n$. Their success probabilities satisfy
--
--   $$
--   \begin{aligned}
--   \tfrac12\omega_n(R)&\le s_n(a_n)\le2\omega_n(R),\\
--   \tfrac12\omega_n(R)&\le s_n(m_n)\le3\omega_n(R).
--   \end{aligned}
--   $$
--
--   2. The operational limit at the prescribed count exists and satisfies
--
--   $$
--   E(M,r)=\lim_{n\to\infty}-\frac1n\log_2 s_n(m_n)
--   =-\log_2\Lambda(R).
--   $$
--
--   3. When $r>C(M)$, one has $0<E(M,r)\le r-C(M)$.
--
--   This identifies the decoding exponent of a computably constructed channel with the decay rate of its source channel's Schmidt overlap.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Equation (22), lines 1875–1889, and Section VIII, lines 2273–2342. The factor three at the ceiling count is from the accompanying Lean proof.

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Data.Nat.Log
open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong
open Nonadditivity RegularizedHolevo

theorem Noncomputability.Advances.Strong.manuscript_decoding :
    ∃ (M : Channel → Channel) (f : MatrixCode → MatrixCode), Computable f ∧
      (∀ s T, Encodes s T → Encodes (f s) (M T)) ∧ ∀ T,
        let D := Nat.clog 2 T.output
        (M T).output = 2 ^ D ∧
        (∀ n, (M T).c n = (D : ℝ) - T.h n) ∧
        (M T).C = (D : ℝ) - T.hInf ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ D →
          let r := (D : ℝ) - R
          (∀ n : ℕ,
            let m := count r n
            let k := rankBudget R n
            let a := (2 ^ D) ^ (n + 1) / k
            a * k = (2 ^ D) ^ (n + 1) ∧ m ≤ a ∧ a < 2 * m ∧
            overlap T R n / 2 ≤ success (positiveTensorPower (M T).kraus n) a ∧
            success (positiveTensorPower (M T).kraus n) a ≤ 2 * overlap T R n ∧
            overlap T R n / 2 ≤ block (M T) r n ∧ block (M T) r n ≤ 3 * overlap T R n) ∧
          HasExponent (M T) r (-Scalar.log2 (Lambda T R)) ∧
          ((M T).C < r → 0 < -Scalar.log2 (Lambda T R) ∧
            -Scalar.log2 (Lambda T R) ≤ r - (M T).C) := by sorry
