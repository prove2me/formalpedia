-- Prove2me | Theorems.hex_ce.hex_4a.Thm_QubitTracking_lemma_7_1_offcoset
-- name    : QubitTracking.lemma_7_1_offcoset
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:02:06.697416+00:00
-- url     : https://prove2.me/theorems/ce4a7d58-d8fa-5a33-bf7a-2d6eea63e277
-- title:
--   Lemma 7.1 (off-coset query weight) — the first stage of the middle player almost never queries a point of T+v outside the anchor's coset of S
-- statement:
--   Let $n(\lambda), m(\lambda)$ be polynomially bounded with $n(\lambda), m(\lambda) \ge \lambda$, and let $\mathcal A$ be an efficient adversary family for the multi-stage search monogamy game of Definition 6.1 with $n_e = n$ and $m_0 = m_1 = m$ (`MSEfficient A .search`). A sample $\omega$ of the game fixes the change of basis $U$, the shifts $u, v$ and the stage value $b_0$; $S \subseteq T \subseteq \mathbb F_2^{3n}$ are spanned by the first $n$ and the first $2n$ columns of $U$. Let $\psi_{\omega,i}$ be the (unnormalized) state obtained from the state after $\mathcal A^0_M$, projected on not aborting, by running the first $i$ gates of $\mathcal A^1_M$. Then there is a negligible function $\nu$ such that for every $\lambda$ and every position $i$ at which $\mathcal A^1_M$ queries the stage-0 oracle $\mathcal O^{b_0}_{T+v}$, on input wires $\mathsf{inp}$,
--   $$\mathbb E_\omega \Big[ \sum_{f} \big|\psi_{\omega,i}(f)\big|^2 \cdot \mathbf 1\big[\, z \in T+v \ \text{ and } \ z - U(0^n \times x \times 0^n) - v \notin S \,\big] \Big] \le \nu(\lambda),$$
--   where $f$ runs over the computational basis states of the anchor and the adversary's wires, $z = f|_{\mathsf{inp}}$ is the queried point and $x = f|_{\mathbf A}$ is the value of the anchor register. In words: the weight of stage-0 queries that hit $T+v$ in a coset of $S$ other than the one the vessel was prepared in, given the anchor's standard-basis value, is negligible.
--
--   This is the fact behind the hybrid argument proving Lemma 7.1 (pp. 50-51), where the paper states in Claim 7.2 that "For a uniform random $x$, the expected statistical distance between $P_{D,x}$ and $P'_{D,x}$ is negligible" (the distributions of the compressed-oracle database with the stage oracle answering through $\mathsf{Can}_S(z)$, respectively through $\mathsf{Can}_S(w_x)$ for the coset representative $w_x$ determined by the anchor value $x$), and after Claim 7.3 that "There is at most one non-$\bot$ entry in the database because the only place that can be accessed is $\mathsf{Can}_S(w_x)$." The paper derives it from the subspace-hiding Lemmas 5.1 and 5.3.
--
--   **Formalization note.** The statement is not displayed in the paper in this form: it is the query-weight formulation of Claims 7.2 and 7.3, without a compressed oracle, since in the multi-stage game the stage-0 oracle returns one value $b_0$ on all of $T+v$. The weight is not divided by the probability of not aborting; the paper conditions on not aborting with that probability inverse polynomial, and under that assumption the two forms are equivalent. Positions at which $\mathcal A^1_M$ does not query the stage-0 oracle satisfy no hypothesis. The negligible function may depend on the adversary but not on the position $i$. The expectation is over the whole sample of the game; $b_1$ and the two basis bits play no role. The condition $z - U(0^n\times x\times 0^n) - v \notin S$, for $z \in T + v$, says that the middle $n$ coordinates of $U^{-1}(z-v)$ differ from $x$.
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 49-51, proof of Lemma 7.1 (Claims 7.2 and 7.3).

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

set_option autoImplicit false

open Matrix

namespace QubitTracking

open Classical in
theorem lemma_7_1_offcoset (n m : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hm : PPADSIS.SubexpSIS.PolyBounded m) (hnl : ∀ l, l ≤ n l ∧ l ≤ m l)
    (A : (l : ℕ) → MSAdv (n l) (n l) (m l) (m l)) (hA : MSEfficient A .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ (l i : ℕ) (inp : Fin (n l + n l + n l) → (A l).W) (out : Fin (m l + 1) → (A l).W),
        ((A l).g1M 0)[i]? = some (Gate.query GOrc.stage0 inp out) →
        (avg fun ω : GSample (n l) (n l) (m l) (m l) =>
          ∑ f : Bits (Fin (n l) ⊕ (A l).W),
            if cosetMem ω.1 ω.2.1 ω.2.2.1 0 (fun j => f (Sum.inr (inp j))) ∧
                (fun j => f (Sum.inr (inp j))) -
                    (ω.1 : Matrix (Fin (n l + n l + n l)) (Fin (n l + n l + n l)) (ZMod 2)) *ᵥ
                      blk (nh := n l) (ns := n l) 0 (fun j => f (Sum.inl j)) 0 -
                    anchorV (n l) (n l) (n l) ω.1 ω.2.2.1 ∉ anchorS (n l) ω.1
            then Complex.normSq
              (((A l).gmat (gOrc .search ω) (((A l).g1M 0).take i) *ᵥ (A l).afterM0 .search ω) f)
            else 0) ≤ ν l := by sorry

end QubitTracking
