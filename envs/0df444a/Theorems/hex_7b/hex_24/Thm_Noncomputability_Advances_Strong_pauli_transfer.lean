-- Prove2me | Theorems.hex_7b.hex_24.Thm_Noncomputability_Advances_Strong_pauli_transfer
-- name    : Noncomputability.Advances.Strong.pauli_transfer
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:16:40.934473+00:00
-- url     : https://prove2.me/theorems/7b248a6f-bc1a-5663-b7d0-04ba5b1f67e9
-- title:
--   A computable Pauli extension transfers minimum entropy to classical capacity
-- statement:
--   For any finite-dimensional channel $N$ let $D=\lceil\log_2 d_{\rm out}(N)\rceil$. Write $h_n$ for minimum output entropy per use, $h_\infty=\inf_n h_n$, $c_n$ for optimal Holevo information per use and $C=\sup_n c_n$, all in bits.
--
--   There is a single channel transformation $N\mapsto M$ computable on real rational Choi descriptions, with output dimension $2^D$, such that
--
--   $$
--   c_n(M)=D-h_n(N)\quad(n\ge1),\qquad C(M)=D-h_\infty(N).
--   $$
--
--   For $0\le R\le D$, put $r=D-R$ and $K_n=2^{\lfloor nR\rfloor}$. Let $\omega_n(R)$ be the greatest mass of the leading $K_n$ output eigenvalues of $N^{\otimes n}$ over pure inputs, with zero padding. Write $s_n(m)$ for the optimal average decoding success on $M^{\otimes n}$ for $m$ equiprobable messages, using arbitrary joint input states and complete measurements. For every such rate and every $n\ge1$,
--
--   $$
--   \tfrac12\omega_n(R)\le s_n(\lceil 2^{nr}\rceil)\le3\omega_n(R).
--   $$
--
--   The same channel simultaneously gives the entropy identities and the finite decoding estimates.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Equation (22), lines 1875–1889, and Section VIII, lines 2273–2326. The factor three at the ceiling count is from the accompanying Lean proof.

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Data.Nat.Log
open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong

theorem Noncomputability.Advances.Strong.pauli_transfer :
    ∃ (M : Channel → Channel) (f : MatrixCode → MatrixCode), Computable f ∧
      (∀ s T, Encodes s T → Encodes (f s) (M T)) ∧ ∀ T,
        (M T).output = 2^(Nat.clog 2 T.output) ∧
        (∀ n, (M T).c n = (Nat.clog 2 T.output : ℝ) - T.h n) ∧
        (M T).C = (Nat.clog 2 T.output : ℝ) - T.hInf ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ (Nat.clog 2 T.output : ℝ) → ∀ n,
          overlap T R n / 2 ≤ block (M T) ((Nat.clog 2 T.output : ℝ) - R) n ∧
          block (M T) ((Nat.clog 2 T.output : ℝ) - R) n ≤ 3 * overlap T R n := by sorry
