-- Prove2me | Theorems.hex_7a.hex_c2.Thm_QRandSelfRed_lemma_4_7
-- name    : QRandSelfRed.lemma_4_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:39.142481+00:00
-- url     : https://prove2.me/theorems/7ac2e28c-8ac5-5528-840e-311cb9745fae
-- title:
--   Lemma 4.7 — quantum search and descent find a minimal bad node w.p. ≥ 1 − δ, return Fail surely if none, within the √N_𝒯 log(1/δ) bounds
-- statement:
--   There is a universal constant $C$ such that for every finite field, $n$, $b,\kappa\in[n]$, $t\ge1$, $R$, $0<\delta<1$, $x$, $G$ and table $\Omega$ ($K=q^{|G|}R$, $N_{\mathcal T}=2^{h+1}-1$ the number of nodes) there is a randomized circuit family (fixed before $M$ and $\mathcal O$; an output node register in an injective encoding and a `found` wire, `found` $=0$ meaning Fail) such that for every $M$ and $\mathcal O$: if some node is bad, then with probability $\ge1-\delta$ the outcome has `found` $=1$ and a minimal bad node in the output register; if no node is bad, `found` $=1$ has probability zero (Fail with probability one); and on every seed: no $U_{\mathcal O}^\dagger$, at most $C\,K\sqrt{N_{\mathcal T}}\log_2(2/\delta)\,\mathrm{pl}$ queries to $U_{\mathcal O}$, at most $C(Kn+b\sqrt{n\kappa})\sqrt{N_{\mathcal T}}\log_2(2/\delta)\,\mathrm{pl}$ queries to $U_M$, time at most $C(KT+\Psi(n,b,\kappa))\sqrt{N_{\mathcal T}}\log_2(2/\delta)\,\mathrm{pl}$ for every $T\ge n$, with $\mathrm{pl}=(\log_2(2+n+q+2^t+K+1/\delta))^C$.
--
--   Differences from the source:
--   - reading: "a minimal bad node can be found" / "the first search returns Fail" → the measured outcome: found = 1 and the output register holds the encoding of a minimal bad node / found = 0; reason: the procedure's output is read off the final measurement
--   - reading: Õ(·) in the resource bounds → polylog factor (log₂(2 + n + q + 2^t + K + 1/δ))^C; reason: Õ hides polylog(n, q, 1/ε, 1/δ); t = O(log 1/ε), log K = polylog(q, 1/ε)
--   - reading: the factor log(1/δ) with δ ∈ (0,1) → log₂(2/δ) = 1 + log₂(1/δ); reason: log(1/δ) → 0 as δ → 1 while any procedure makes at least one query; the additive 1 is the usual convention and changes nothing for δ ≤ 1/2
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
--   - reading: resource bounds of the algorithm → bounds on every seed (worst case over the internal randomness); reason: the paper's algorithm has fixed worst-case bounds; this is at least as strong as an expected bound
--   - encoding: input oracles U_M and U_𝒪 only (no inverse access outside Appendix B) → circuits with nAdj = 0 (no use of the adjoint of the second slot); reason: the second slot also allows the adjoint, needed for Theorem B.1; requiring zero adjoint uses is exactly the Section 4 oracle set
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - encoding: t from Lemma 3.1 → any t ≥ 1; reason: every t of the paper is ≥ 1
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 4.7, p. 25

import Definitions.hex_b5.hex_39.Def_QRandSelfRed_Tree
import Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle

namespace QRandSelfRed

open Matrix

/-- **Lemma 4.7** (arXiv:2609.39823v1, Lemma 4.7, p. 25). "Fix `G` and `Ω`, and an error
parameter `δ ∈ (0, 1)`. If a bad node exists, then a minimal bad node can be found with
probability at least `1 − δ`. If no bad node exists, the first search returns Fail with
probability one. The resource bounds are queries to `U_𝒪`: `Õ(K√N_𝒯 log(1/δ))`; queries to
`U_M`: `Õ((Kn + b√(nκ))√N_𝒯 log(1/δ))`; time: `Õ((KT + Ψ(n, b, κ))√N_𝒯 log(1/δ))`."

With one universal `C`: for every field, `n`, `b, κ ∈ [n]`, `t ≥ 1`, `R`, `δ ∈ (0,1)`, `x`, `G`
and table `Ω` (`K = q^{|G|}R`, `N_𝒯 = 2^{h+1} − 1` the number of tree nodes) there is a
randomized circuit family (fixed before `M` and `𝒪`; layout, injective node encoding, an output
node register and a `found` wire; `found = 0` is Fail) such that for every `M` and `𝒪`: if a bad
node exists, the outcome is (`found = 1` and a minimal bad node in the output register) with
probability `≥ 1 − δ`; if no node is bad, `found = 1` has probability `0`; and on every seed: no
`U_𝒪†` query, `U_𝒪`-queries `≤ C K √N_𝒯 log₂(2/δ) polylog`, `U_M`-queries
`≤ C (Kn + b√(nκ)) √N_𝒯 log₂(2/δ) polylog`, time `≤ C (KT + Ψ(n,b,κ)) √N_𝒯 log₂(2/δ) polylog`
for every `T ≥ n`, with `polylog = (log₂(2 + n + q + 2^t + K + 1/δ))^C`. -/
theorem lemma_4_7 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (n b κ t R : ℕ) (δ : ℝ)
        (x : Fin n → 𝔽) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (Ω : Table 𝔽 n G.length t R),
        1 ≤ b → b ≤ n → 1 ≤ κ → κ ≤ n → 1 ≤ t → 0 < δ → δ < 1 →
        ∃ (L : FieldLayout 𝔽 n) (W nl : ℕ) (nenc : Node (treeHeight n b) → Fin nl → Bool),
          Function.Injective nenc ∧
          ∃ (out : Fin nl ↪ Fin W) (found : Fin W) (A : RandCirc W (MWires L) (OWires L)),
            found ∉ Set.range out ∧
            (∀ σ : Fin (A.S + 1),
              (A.circ σ).nAdj = 0 ∧
              ((A.circ σ).nO : ℝ) ≤ C * ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) *
                  Real.sqrt (numNodes (treeHeight n b)) * logInv δ *
                polylog C ((n : ℝ) + Fintype.card 𝔽 + (2 : ℝ) ^ t +
                  ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) + 1 / δ) ∧
              ((A.circ σ).nM : ℝ) ≤ C * (((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) * n +
                  b * Real.sqrt ((n : ℝ) * κ)) * Real.sqrt (numNodes (treeHeight n b)) *
                  logInv δ *
                polylog C ((n : ℝ) + Fintype.card 𝔽 + (2 : ℝ) ^ t +
                  ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) + 1 / δ) ∧
              ∀ T : ℕ, n ≤ T →
                ((A.circ σ).time T : ℝ) ≤ C * (((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) * T +
                    Psi n b κ) * Real.sqrt (numNodes (treeHeight n b)) * logInv δ *
                  polylog C ((n : ℝ) + Fintype.card 𝔽 + (2 : ℝ) ^ t +
                    ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) + 1 / δ)) ∧
            ∀ (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)),
              ((∃ u : Node (treeHeight n b), IsBad M x b (selLabel M O G Ω x b) u) →
                A.prob (UMmat L M) (UOmat L O) (zeroStr W)
                  (fun s => s found = true ∧ ∃ u : Node (treeHeight n b), IsMinimalBad M x b (selLabel M O G Ω x b) u ∧
                    ∀ j, s (out j) = nenc u j) ≥ 1 - δ) ∧
              ((¬ ∃ u : Node (treeHeight n b), IsBad M x b (selLabel M O G Ω x b) u) →
                A.prob (UMmat L M) (UOmat L O) (zeroStr W) (fun s => s found = true) = 0)
          := by sorry
