-- Prove2me | Theorems.hex_58.hex_b0.Thm_ObfArbQC_lemma_3_19
-- name    : ObfArbQC.lemma_3_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:28.009679+00:00
-- url     : https://prove2.me/theorems/58b04e57-367a-50e6-8f8f-7c5d727d0530
-- title:
--   Lemma 3.19: the S-preserving path-recording oracle is efficient and indistinguishable from $\mu^{\mathsf{Haar}}_{S^\perp}$
-- statement:
--   Let $d=n^{\omega(1)}$ with $d(n)\le2^n$, $S=\mathrm{span}\{|x\rangle:x\in\{0,1\}^n\setminus[d]\}$, and let $\mathcal O_{\mathsf{record}}$ be the $S$-preserving path-recording oracle (Definition 3.17 extended by (5), (6)). Then
--
--   1. $\mathcal O_{\mathsf{record}}$ and $\mathcal O^\dagger_{\mathsf{record}}$ can be implemented in $\mathrm{poly}(n)$ time: for every polynomial bound $q$ on the relation sizes there are uniform polynomial-time circuits which, on the qubit encoding of $|x\rangle|L\rangle|R\rangle$ with $|L|+|R|<q(n)$ (ancillas $|0\rangle$ in and out), act as $\mathcal O_{\mathsf{record}}$, respectively $\mathcal O^\dagger_{\mathsf{record}}$, up to operator-norm error $2^{-n}$;
--   2. for every $\mathrm{poly}(n)$-query oracle adversary $\mathcal A$ with queries in any order,
--   $$\Big|\Pr_{\mathcal O\leftarrow\mu^{\mathsf{Haar}}_{S^\perp}}\big[1\leftarrow\mathcal A^{\mathcal O,\mathcal O^\dagger}\big]-\Pr_{L\leftarrow|\varnothing\rangle,R\leftarrow|\varnothing\rangle}\big[1\leftarrow\mathcal A^{\mathcal O_{\mathsf{record}},\mathcal O^\dagger_{\mathsf{record}}}\big]\Big|\le\mathsf{negl}(n).$$
--
--   The lemma lets Algorithm 1 simulate forward and inverse queries to a Haar-random unitary on $S^\perp$ efficiently and statistically.
--
--   Differences from the source:
--   - reading: O_record, O_record^† can be implemented in poly(n)-time → for every polynomial q, uniform polynomial-time circuits (generated from 1^n and d(n)) whose compression to the encoded subspace of relations with |L| + |R| < q(n), ancillas |0⟩ in and out, is within 2^{-n} in operator norm of O_record (resp. O_record^†) restricted to that subspace; reason: the paper's relation registers are unbounded; an adversary with q(n) queries only reaches relations of total size below q(n), and an implementation needs a fixed qubit encoding of relations (sizes in unary, pairs in sorted order)
--   - reading: poly(n)-query oracle adversary → computationally unbounded adversaries with t(n) ≤ poly(n) forward/inverse queries in any order; reason: the paper's query model
--   - encoding: relation registers over pairs in [d]^2 → registers over pairs of n-bit strings; O^L, O^R are 0 off the span of the vectors where the definition prescribes them; reason: only pairs in [d]^2 are reached from |∅⟩|∅⟩, so the experiment is the paper's
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Lemma 3.19 and Section 3.4, pp. 23-25 (PDF 23-25)

import Mathlib
import Definitions.hex_f3.hex_c3.Def_ObfArbQC_SPRU_Defs
import Definitions.hex_25.hex_bd.Def_ObfArbQC_PathRec_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Lemma 3.19** (arXiv:2601.08969v2, p. 25), the `S`-preserving path-recording oracle: let
`d = n^{ω(1)}` (`d(n) ≤ 2^n`) and `S = span{|x⟩}_{x ∈ {0,1}^n ∖ [d]}`.
1. `O_record` and `O†_record` can be implemented in `poly(n)` time: for every polynomial bound `q`
   on the relation sizes, uniform polynomial-time circuits act, on the qubit encoding of
   `|x⟩|L⟩|R⟩` with `|L| + |R| < q(n)` (ancillas `|0⟩` in and out), as `O_record` and `O†_record` up to
   operator-norm error `2^{−n}`;
2. for every `poly(n)`-query oracle adversary with queries in any order,
   `|Pr_{O ← μ^Haar_{S^⊥}}[1 ← A^{O,O†}] − Pr_{L←|∅⟩,R←|∅⟩}[1 ← A^{O_record, O†_record}]| ≤ negl(n)`. -/
theorem lemma_3_19 (d : ℕ → ℕ) (hd : SuperPoly d) (hdn : ∀ n, d n ≤ 2 ^ n) :
    (∀ q : ℕ → ℕ, PolyBounded q →
      ∃ P Pinv : (n : ℕ) → Prog 0 noPorts 0 0,
        UniformQPT (fun n : ℕ => pairS (unary n) (encBin (d n))) P ∧
        UniformQPT (fun n : ℕ => pairS (unary n) (encBin (d n))) Pinv ∧
        ∀ n,
          n + 2 * (q n + q n * (2 * n)) ≤ (P n).w ∧
          n + 2 * (q n + q n * (2 * n)) ≤ (Pinv n).w ∧
          opNorm ((relEnc n (d n) (q n) (P n).w)ᴴ * (P n).uMat * relEnc n (d n) (q n) (P n).w *
              relBelow n (d n) (q n) - recO n (d n) * relBelow n (d n) (q n)) ≤
            (2 : ℝ) ^ (-(n : ℤ)) ∧
          opNorm ((relEnc n (d n) (q n) (Pinv n).w)ᴴ * (Pinv n).uMat *
              relEnc n (d n) (q n) (Pinv n).w * relBelow n (d n) (q n) -
              (recO n (d n))ᴴ * relBelow n (d n) (q n)) ≤ (2 : ℝ) ^ (-(n : ℤ))) ∧
    (∀ t : ℕ → ℕ, PolyQueries t → ∀ A : (n : ℕ) → QAdv (Bits n) (t n),
      ∃ ν, Negligible ν ∧ ∀ n,
        |∫ V : UGrp (Bits n), (A n).acceptU (V : QOp n) ∂(haarOn (lowCoords n (d n))) -
          acceptRec (d n) (A n)| ≤ ν n) := by sorry

end ObfArbQC
