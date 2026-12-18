-- Prove2me | Theorems.hex_68.hex_51.Thm_NoLowDegTest_lemma_3_3
-- name    : NoLowDegTest.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:21.167108+00:00
-- url     : https://prove2.me/theorems/68514a34-eb6f-5429-bf7f-f5f1acf2ca93
-- title:
--   Lemma 3.3 — $\tfrac12\|\rho^t_C-\rho^t_{\mathrm{all}}\|_1=\mathbb E_{s\sim\mathcal S}[\nu(\mathcal E_s)]$
-- statement:
--   Let $q$ be prime, $C\subseteq\mathbb F_q^n$ a linear code with generator matrix $G\in\mathbb F_q^{k\times n}$, and $t\in\mathbb N$. Let $\mathcal S$ be the law of $Ge_t$ ($e_t\sim\mathcal E^t_{n,q}$) and $\mathcal E_s$ the law of $e_t$ conditioned on $Ge_t=s$. Then
--   $$\tfrac12\|\rho^t_C-\rho^t_{\mathrm{all}}\|_1=\mathbb E_{s\sim\mathcal S}[\nu(\mathcal E_s)]=\sum_{s:\mathcal S(s)>0}\mathcal S(s)\,\nu(\mathcal E_s).$$
--
--   Differences from the source:
--   - encoding: [n] and F_q^n → a finite index type ι and F_q^ι (n = |ι|; the empty index type is admitted, where the statement holds trivially); reason: same objects with n = |ι|
--   - generalization: generator matrix G ∈ F_q^{k×n} of C (rows a basis) → any G : Matrix (Fin k) ι (ZMod q) whose rows span C; reason: the proof uses only ker G = C^⊥ (Lemma 2.9); a basis matrix is a special case
--   - encoding: E_{s∼S}[ν(E_s)] → Σ_s (if 0 < S(s) then S(s) · ν(E_s) else 0); reason: E_s is undefined when S(s) = 0, and those s have weight 0 in the expectation
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 3.3, p. 11

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 3.3, arXiv:2608.00265v1, p. 11: for a linear code `C` with generator matrix
`G ∈ F_q^{k×n}`, `½‖ρ^t_C − ρ^t_all‖₁ = E_{s∼S}[ν(E_s)]`, where `S` is the law of `G e_t` and `E_s` the
law of `e_t` conditioned on `G e_t = s`; the expectation is the sum over the `s` with `S(s) > 0`. -/
theorem lemma_3_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) :
    traceNorm (rho C t - rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) / 2 =
      (∑ s : Fin k → ZMod q,
        if 0 < synProb G t s then synProb G t s * nu (condLaw G t s) else 0) := by sorry

end NoLowDegTest
