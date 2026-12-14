-- Prove2me | Theorems.hex_97.hex_79.Thm_LocalLindbladLearn_lemma_3_9
-- name    : LocalLindbladLearn.lemma_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:14.793229+00:00
-- url     : https://prove2.me/theorems/97792031-66e0-587b-9410-f5b7c169775f
-- title:
--   Coefficient recovery stability (Algorithms 2 and 3)
-- statement:
--   Let $\mathcal L$ be a $k$-local Lindbladian on $n$ qubits with $\chi$-matrix $\chi$, let $D\ge\mathfrak d_{\mathrm{dis}}$, and let $\hat L$ be any real estimates with
--   $$\max_{(v,w)\in\mathcal T_k}|\hat L_{vw}-L_{vw}|\le\eta .$$
--   Then:
--
--   1. every local extension sum computed by Eq. (22) from $\hat L$, on any region $S$ with $|S|\le k$ and any $u,b$ supported on $S$, has error at most $\eta$;
--   2. Algorithm 2 recovers every candidate entry — every dissipative $(b,c)\in\Gamma_k$ and every boundary entry $(0,u)$, $(u,0)$ with $u\in\mathcal P_{n,k}$ — with $|\hat\chi_{bc}-\chi_{bc}|\le K_{\mathrm{den}}\eta$;
--   3. Algorithm 3 (inputs $D$, $\eta$) recovers every candidate entry with $|\hat\chi_{bc}-\chi_{bc}|\le K_{\mathrm{deg}}\eta$;
--   4. running Algorithm 2 if $K_{\mathrm{den}}\le K_{\mathrm{deg}}$ and Algorithm 3 otherwise gives $|\hat\chi_{bc}-\chi_{bc}|\le K_{\mathrm{rec}}\eta$, $K_{\mathrm{rec}}=\min\{K_{\mathrm{deg}},K_{\mathrm{den}}\}$.
--
--   Differences from the source:
--   - generalization: Algorithm 3 run with the dissipative site degree $\mathfrak d_{\mathrm{dis}}$ and $K_{\mathrm{deg}}=2\sum_{j<k}(2\mathfrak d_{\mathrm{dis}})^j$ → any input $D\ge\mathfrak d_{\mathrm{dis}}$, with $K_{\mathrm{deg}}$ computed from $D$; reason: the proof uses only that a candidate has at most $\mathfrak d_{\mathrm{dis}}\le D$ true aliases; $D=\mathfrak d_{\mathrm{dis}}$ is the paper's statement
--   - generalization: every local extension sum computed by the algorithm → every $S$ with $|S|\le k$ and $u,b$ supported on $S$; reason: the computed sums are those with $S=\mathrm{supp}(b,b\oplus u)$, $|S|\le k$, a special case
--   - reading: "running the algorithm with the smaller recovery factor" → Algorithm 2 if $K_{\mathrm{den}}\le K_{\mathrm{deg}}$, else Algorithm 3 (`recChi`); reason: the selection rule of the proof of Theorem 3.11 (p. 34)
--   - encoding: an $n$-qubit, $k$-local Lindbladian (with $n,k\ge1$ implicit) → hypotheses `1 ≤ n`, `1 ≤ k`; reason: nondegeneracy: excludes only the empty system and the Lindbladian with no terms
--   - encoding: PTM entries $R_{vw}(t)$, $L_{vw}$ (real) → real parts of $2^{-n}\operatorname{tr}(\cdot)$; reason: the traces are real for a Lindbladian; same values
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Lemma 3.9, p. 31 (PDF 33)

import Mathlib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_b0.hex_4e.Def_LocalLindbladLearn_Recovery
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Lemma 3.9 (Coefficient recovery stability, p. 31, PDF 33), arXiv:2606.20535v3. If the estimates
satisfy `max_{(v,w) ∈ 𝒯_k} |L̂_vw − L_vw| ≤ η`, then every local extension sum computed by Eq. (22)
from `L̂` (on any region `S` with `|S| ≤ k`) has error at most `η`; every candidate entry
(dissipative `(b, c) ∈ Γ_k` or boundary `(0, u)`, `(u, 0)` with `u ∈ 𝒫_{n,k}`) is recovered with
error at most `K_den η` by Algorithm 2 and at most `K_deg η` by Algorithm 3 (run with any
`D ≥ 𝔡_dis`); and the algorithm with the smaller recovery factor has error at most `K_rec η`. -/
theorem lemma_3_9 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (c : Coeffs n)
    (hc : IsLindbladCoeffs c) (hloc : IsKLocal k c) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ)
    (hL : ∀ p ∈ Tk n k, |Lhat p.1 p.2 - ptmL c p.1 p.2| ≤ η) (D : ℕ) (hD : ddis k c ≤ D) :
    (∀ S : Finset (Fin n), S.card ≤ k → ∀ u b : Pauli n, support u ⊆ S → support b ⊆ S →
        ‖eq22Inv (fun v w => (Lhat v w : ℂ)) S u b - localExtSum (chiCoeff (gen c)) S u b‖ ≤ η) ∧
      (∀ p ∈ candidates n k, ‖alg2Chi k Lhat p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ (Kden n k : ℝ) * η) ∧
      (∀ p ∈ candidates n k, ‖alg3Chi k D η Lhat p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ Kdeg D k * η) ∧
      ∀ p ∈ candidates n k, ‖recChi k D η Lhat p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ Krec n k D * η := by sorry

end LocalLindbladLearn
