-- Prove2me | Theorems.hex_6e.hex_00.Thm_IDPDilation_lemma_8_multiplier_bound
-- name    : IDPDilation.lemma_8_multiplier_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:21.936152+00:00
-- url     : https://prove2.me/theorems/6e008d01-7913-51ec-a01b-9fb51cd636c0
-- title:
--   Lemma 8 of Ligthart: $M=n\cdot\mathrm{lcm}\{1,\dots,\lfloor(\sqrt m\Delta)^m\rfloor\}\le(2\Delta+1)^m16^{(\sqrt m\Delta)^m}$
-- statement:
--   Let $m,\Delta\ge0$ be integers and put $\Delta'=\max\{\Delta,1\}$ and $K=\lfloor(\sqrt m\,\Delta')^m\rfloor$. Let
--
--   $$n=\big|\{-\Delta,-\Delta+1,\dots,\Delta\}^m\big|,\qquad N=\mathrm{lcm}\{1,2,\dots,K\},\qquad M=n\cdot N .$$
--
--   Then $M$ is a positive integer and
--
--   $$M\ \le\ (2\Delta+1)^m\cdot16^{K}.$$
--
--   In the proof of Lemma 8 of Ligthart, after Claim 8.1 reduces to the matrix whose columns are all $n=(2\Delta+1)^m$ vectors of $\{-\Delta,\dots,\Delta\}^m$, the IDP is established by the dilation $M=n\cdot N$. Here $N$ makes the polyhedron integral and the extra factor $n$ yields the IDP. This statement is the resulting explicit bound $M\le(2\Delta+1)^m\cdot2^{O((\sqrt m\Delta)^m)}$, with the constant made concrete through $\mathrm{lcm}\{1,\dots,K\}\le16^K$.
--
--   **Formalization Note** $n$ is written as the cardinality of the function type $\mathrm{Fin}\,m\to[-\Delta,\Delta]\cap\mathbb Z$, i.e. the number of possible columns.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 8, p. 9: 'it suffices to prove Lemma 8 for the matrix A with column set {−∆, −∆+1, ..., ∆}^m which has n = (2∆+1)^m columns. ... for N = lcm{1, 2, ..., ⌊(√m∆)^m⌋} ≤ 2^{O((√m∆)^m)}, the dilated polyhedron P = N·{x ∈ R^n_{≥0} : Ax = b} is integral ... Therefore, M = n·N ≤ (2∆+1)^m · 2^{O((√m∆)^m)} suffices.'

import Mathlib

namespace IDPDilation

theorem lemma_8_multiplier_bound (m Δ : ℕ) :
    0 < Fintype.card (Fin m → (Finset.Icc (-(Δ : ℤ)) Δ)) *
        (Finset.Icc 1 ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊).lcm id ∧
      Fintype.card (Fin m → (Finset.Icc (-(Δ : ℤ)) Δ)) *
        (Finset.Icc 1 ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊).lcm id ≤
      (2 * Δ + 1) ^ m * 16 ^ ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊ := by sorry

end IDPDilation
