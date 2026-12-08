-- Prove2me | Theorems.hex_b3.hex_db.Thm_XiaoAffineDiag_theorem_3
-- name    : XiaoAffineDiag.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:39.653635+00:00
-- url     : https://prove2.me/theorems/b3db4f8e-44e3-5f11-8c28-d6f471bf4fe2
-- title:
--   Theorem 3 — exact $\langle M^{(\mathbf r)}\rangle_e$ for $\ell\le4$; syndrome law (5) and exact polynomial-time sampling (Algorithm 1) for $\ell\le3$
-- statement:
--   **Setting.** $|\Omega\rangle$ is a pure stabilizer input with tableau $S$, and $C$ is a layered level-$\ell$ affine–diagonal circuit with unitary $U$. $e$ is a circuit-level Pauli fault configuration. $M_1,\dots,M_m$ are commuting Hermitian Pauli checks, each fixing the ideal output $U|\Omega\rangle$. Expectations are taken on the noisy output: $\langle A\rangle_e=\operatorname{Tr}(A\rho_e)$ and $\Pr(\mathbf s|e)=\operatorname{Tr}(\Pi_{\mathbf s}\rho_e)$.
--
--   1. ($\ell\le4$) One deterministic word-RAM program computes $\langle M^{(\mathbf r)}\rangle_e$ exactly, as an element of $\mathbb Z[\zeta_8][1/2]$, from $(C,S,M,e,\mathbf r)$. It halts within $c\,(n+m+|C|+T+1)^k$.
--   2. ($\ell\le3$) $\langle M^{(\mathbf r)}\rangle_e\in\{0,\pm1\}$ for every $\mathbf r$, and $V=\{\mathbf r:\langle M^{(\mathbf r)}\rangle_e=\pm1\}$ is a linear subspace of $\mathbb Z_2^m$. Some $\mathbf s_0$ has $(-1)^{\mathbf r\cdot\mathbf s_0}=\langle M^{(\mathbf r)}\rangle_e$ on $V$, and for every such $\mathbf s_0$, $\Pr(\mathbf s|e)=2^{-(m-\dim V)}\mathbf 1_{V^\perp}(\mathbf s+\mathbf s_0)$ (Eq. (5)).
--   3. ($\ell\le3$, Algorithm 1) $V=\ker B^T$ for $B_{ij}=\langle K_i,S_j\rangle$, $K_i=[(e^{\rm ini})^\dagger,M_i^{\rm ini}]$. Take any basis matrix $G$ of $V$, any $\mathbf a$ with $(-1)^{a_i}=\langle M^{(G_i)}\rangle_e$, any solution $\mathbf s_0$ of $G\mathbf s_0=\mathbf a$, and any basis $N$ of $\ker G$. Then the law of $\mathbf s_0+N\mathbf z$ ($\mathbf z$ uniform) is exactly $\Pr(\cdot|e)$.
--   4. ($\ell\le3$) One randomized word-RAM program, on input $(C,S,M,e)$, halts within $c\,(n+m+|C|+T+1)^k$ and outputs $\mathbf s$ with law exactly $\Pr(\cdot|e)$.
--   5. ($\ell\le4$, the unbiased stabilizer-check estimators of p. 2) One randomized word-RAM program, on input $(C,S,M,\mathbf r)$ with oracle access to a sampler of the noise law $p$, halts within $c\,(n+m+|C|+T+1)^k$, and its output has finite support and expectation exactly $\sum_ep_e\langle M^{(\mathbf r)}\rangle_e$.
--
--   Differences from the source:
--   - encoding: "efficiently" / "polynomial time" with no cost model fixed → a fixed program of the word RAM of the module `RAM` (unit-cost operations on $O(\log L)$-bit words, longer numbers charged by length), halting on every run within $c\,(n+m+|C|+T+1)^k$ with $c,k$ fixed before all instances; reason: the paper counts unit-cost operations on bits, indices and small-ring entries; one polynomial in the instance size fixed in advance is the meaning of polynomial time
--   - encoding: "stabilizer expectation values can be evaluated" → the program outputs $[a_0,a_1,a_2,a_3,k]$ denoting $(a_0+a_1\zeta+a_2\zeta^2+a_3\zeta^3)2^k$, $\zeta=e^{i\pi/4}$, equal to $\langle M^{(\mathbf r)}\rangle_e$; reason: an exact value needs a finite representation; Eq. (4) makes the value a stabilizer overlap of a diagonal Clifford, which lies in $\mathbb Z[\zeta_8][1/2]$
--   - reading: "commuting stabilizer measurements" → commuting Hermitian Pauli checks $M_i$ with $M_iU|\Omega\rangle=U|\Omega\rangle$; reason: the measured operators are stabilizers of the ideal output (S1.1: "in the absence of noise, the outcomes are fixed by the code"); Eq. (4)'s second equality and (S28) use $M^{\rm ini}\rho_{\rm ini}=\rho_{\rm ini}$
--   - reading: "sampled exactly in polynomial time using Algorithm 1" → clause 3 (steps 3-6 of Algorithm 1 produce exactly $\Pr(\cdot|e)$, for every choice of bases and solutions) and clause 4 (a polynomial-time program samples exactly $\Pr(\cdot|e)$); reason: Algorithm 1 is stated as linear algebra over $\mathbb F_2$, with no machine; its correctness is clause 3 and its running time is witnessed by a program in clause 4
--   - encoding: a stabilizer input state; faults $e_{j-1/2}$, $j=1,\dots,T+1$ → a tableau $S$ ($n$ independent commuting Hermitian Pauli strings) and a unit vector $\Omega$ fixed by it; $e\,j$ for $j=0,\dots,T$; reason: the algorithm reads the tableau; Lean indices start at 0
--   - reading: "for circuits with fourth-level diagonal gates, we construct unbiased estimators of individual stabilizer-check expectation values" (p. 2) → clause 5, an unbiased estimator of $\sum_ep_e\langle M^{(\mathbf r)}\rangle_e$ with the noise given by a sampler oracle; reason: the main text presents this as the $\ell\le4$ consequence of Theorem 3 (sample $e$, evaluate Eq. (4) exactly); the noise is given by a sampler as in Theorems 6 and 7
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Theorem 3, Eq. (5), Algorithm 1, p. 3; restated SM p. 6 (PDF p. 13), proof SM pp. 6-7; fourth-level estimators p. 2

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
import Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM
import Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings
import Definitions.hex_5a.hex_f9.Def_XiaoAffineDiag_fOut

open Matrix

namespace XiaoAffineDiag

/-- **Theorem 3** (Syndrome sampling; arXiv:2610.03605v1, p. 3, Eq. (5) and Algorithm 1; restated
SM p. 6, PDF p. 13). Setting: a pure stabilizer input `|Ω⟩` with tableau `S`; a layered level-`ℓ`
affine–diagonal circuit `C` with ideal unitary `U`; a circuit-level Pauli fault configuration `e`;
commuting Hermitian Pauli checks `M_1, …, M_m`, each stabilizing the ideal output `U|Ω⟩`;
`⟨A⟩_e = Tr(A ρ_e)` and `Pr(s|e) = Tr(Π_s ρ_e)` on the noisy output.

1. (`ℓ ≤ 4`) One deterministic word-RAM program computes `⟨M^(r)⟩_e` exactly (as an element of
   `ℤ[ζ₈][1/2]`) from `(C, S, M, e, r)` within `c · (n + m + |C| + T + 1)^k` steps.
2. (`ℓ ≤ 3`) `⟨M^(r)⟩_e ∈ {0, ±1}` for every `r`; `V = {r : ⟨M^(r)⟩_e = ±1}` is a linear subspace of
   `ℤ₂^m`; some `s₀` has `(−1)^{r·s₀} = ⟨M^(r)⟩_e` on `V`, and for every such `s₀`,
   `Pr(s|e) = 2^{−(m − dim V)} 1_{V⊥}(s + s₀)` (Eq. (5)).
3. (`ℓ ≤ 3`, Algorithm 1) `V = ker Bᵀ` for `B_ij = ⟨K_i, S_j⟩`, `K_i = [(e^ini)†, M_i^ini]` (step 3);
   and for every basis matrix `G` of `V`, every `a` with `(−1)^{a_i} = ⟨M^(G_i)⟩_e`, every solution
   `s₀` of `G s₀ = a` and every basis `N` of `ker G`, the law of `s₀ + N z` (`z` uniform) is
   exactly `Pr(·|e)` (steps 4–6).
4. (`ℓ ≤ 3`) One randomized word-RAM program, on input `(C, S, M, e)`, halts within
   `c · (n + m + |C| + T + 1)^k` steps and outputs `s` with law exactly `Pr(·|e)`.
5. (`ℓ ≤ 4`, unbiased check estimators under noise, p. 2) One randomized word-RAM program, on input
   `(C, S, M, r)` with oracle access to a sampler of the noise law `p` (oracle 0), halts within
   `c · (n + m + |C| + T + 1)^k` steps and outputs a value of finite support whose expectation is
   exactly `Σ_e p_e ⟨M^(r)⟩_e`. -/
theorem theorem_3 :
    (∃ P : Program, IsDeterministic P ∧ ∃ c k : ℕ,
      ∀ (n m ℓ : ℕ) (C : Circuit n) (S : Fin n → PauliString n) (Ω : Vec n)
        (M : Fin m → PauliString n) (e : FaultConfig n C.length) (r : Fin m → ZMod 2),
        ℓ ≤ 4 → C.IsAD ℓ → IsStabState S Ω → IsCommutingHermitian M →
        (∀ i, pauliMat (M i) *ᵥ idealOut C Ω = idealOut C Ω) →
        RunsWithin noOracles P (initConfig (synInput C S M e ++ encBits r))
            (c * instSize m C ^ k) ∧
        ∀ cfg ∈ (runSteps noOracles P (initConfig (synInput C S M e ++ encBits r))
            (c * instSize m C ^ k)).support,
          decValue (output cfg) = noisyExpect C e Ω (checkProd M r)) ∧
    (∀ (n m ℓ : ℕ) (C : Circuit n) (S : Fin n → PauliString n) (Ω : Vec n)
        (M : Fin m → PauliString n) (e : FaultConfig n C.length),
        ℓ ≤ 3 → C.IsAD ℓ → IsStabState S Ω → IsCommutingHermitian M →
        (∀ i, pauliMat (M i) *ᵥ idealOut C Ω = idealOut C Ω) →
        (∀ r, noisyExpect C e Ω (checkProd M r) = 0 ∨ noisyExpect C e Ω (checkProd M r) = 1 ∨
          noisyExpect C e Ω (checkProd M r) = -1) ∧
        (∃ W : Submodule (ZMod 2) (Fin m → ZMod 2), (W : Set (Fin m → ZMod 2)) = detSet C e Ω M ∧
          (∃ s₀ : Fin m → ZMod 2, ∀ r ∈ W, signOf (r ⬝ᵥ s₀) = noisyExpect C e Ω (checkProd M r)) ∧
          ∀ s₀ : Fin m → ZMod 2,
            (∀ r ∈ W, signOf (r ⬝ᵥ s₀) = noisyExpect C e Ω (checkProd M r)) →
            ∀ s, syndProb C e Ω M s =
              (2 : ℝ) ^ (-((m : ℤ) - (Module.finrank (ZMod 2) W : ℤ))) *
                (perpSet (W : Set (Fin m → ZMod 2))).indicator (fun _ => (1 : ℝ)) (s + s₀)) ∧
        (∀ r, r ∈ detSet C e Ω M ↔ (algB C e M S)ᵀ *ᵥ r = 0) ∧
        (∀ (k d : ℕ) (G : Matrix (Fin k) (Fin m) (ZMod 2)) (a : Fin k → ZMod 2)
            (s₀ : Fin m → ZMod 2) (N : Matrix (Fin m) (Fin d) (ZMod 2)),
          LinearIndependent (ZMod 2) (fun i => G i) →
          (Submodule.span (ZMod 2) (Set.range fun i => G i) : Set (Fin m → ZMod 2)) =
            detSet C e Ω M →
          (∀ i, noisyExpect C e Ω (checkProd M (G i)) = signOf (a i)) →
          G *ᵥ s₀ = a →
          LinearIndependent (ZMod 2) (fun j => fun i => N i j) →
          (Submodule.span (ZMod 2) (Set.range fun j => fun i => N i j) :
              Set (Fin m → ZMod 2)) = {s | G *ᵥ s = 0} →
          ∀ s, alg1Law s₀ N s = ENNReal.ofReal (syndProb C e Ω M s))) ∧
    (∃ P : Program, ∃ c k : ℕ,
      ∀ (n m ℓ : ℕ) (C : Circuit n) (S : Fin n → PauliString n) (Ω : Vec n)
        (M : Fin m → PauliString n) (e : FaultConfig n C.length),
        ℓ ≤ 3 → C.IsAD ℓ → IsStabState S Ω → IsCommutingHermitian M →
        (∀ i, pauliMat (M i) *ᵥ idealOut C Ω = idealOut C Ω) →
        RunsWithin noOracles P (initConfig (synInput C S M e)) (c * instSize m C ^ k) ∧
        ∀ s : Fin m → ZMod 2,
          outLaw noOracles P (initConfig (synInput C S M e)) (c * instSize m C ^ k) (encBits s) =
            ENNReal.ofReal (syndProb C e Ω M s)) ∧
    (∃ P : Program, ∃ c k : ℕ,
      ∀ (n m ℓ : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length))
        (S : Fin n → PauliString n) (Ω : Vec n) (M : Fin m → PauliString n) (r : Fin m → ZMod 2),
        ℓ ≤ 4 → C.IsAD ℓ → IsStabState S Ω → IsCommutingHermitian M →
        (∀ i, pauliMat (M i) *ᵥ idealOut C Ω = idealOut C Ω) →
        RunsWithin (noiseOracles p) P (initConfig (fidInput C S M ++ encBits r))
            (c * instSize m C ^ k) ∧
        (outLaw (noiseOracles p) P (initConfig (fidInput C S M ++ encBits r))
            (c * instSize m C ^ k)).support.Finite ∧
        expectOut (outLaw (noiseOracles p) P (initConfig (fidInput C S M ++ encBits r))
            (c * instSize m C ^ k)) decValue = noisyObs C p Ω (checkProd M r)) := by sorry

end XiaoAffineDiag
