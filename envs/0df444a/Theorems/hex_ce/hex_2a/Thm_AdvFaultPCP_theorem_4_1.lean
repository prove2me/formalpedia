-- Prove2me | Theorems.hex_ce.hex_2a.Thm_AdvFaultPCP_theorem_4_1
-- name    : AdvFaultPCP.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:47.873943+00:00
-- url     : https://prove2.me/theorems/ce2a5120-beb8-59c3-9fb0-946111317565
-- title:
--   Theorem 4.1: growing-alphabet mending fault-detecting and fault-tolerant schemes over tensor Reed–Solomon codes (corrected: max(T̄,1) and max(1, log n) in the time bounds)
-- statement:
--   There are absolute constants $C_T>0$ (the $O(\cdot)$ of the time bounds) and $\eta_{Dec}\ge1$ such that for every $u,n,k\in\mathbb N$ with $u\ge4$, $n\ge1$, $k\le n/32$, and every prime power $q\ge n$, there is a family of $[n^u,|K|,\ge(n-8k+1)^u]_q$ codes $C(q,u,n,k,K)$, $K\subseteq[k]^u$, with encoding maps $\mathbb F_q^K\to\mathbb F_q^{[n]^u}$ (codeword dits $[n]^u$, message dits $K$) such that for every circuit $\bar{\mathcal R}$ on $q$-ary dits $K_{[3]}=K_1\sqcup K_2\sqcup K_3$, $K_b=[k]^u$, using time $\bar T$ and gate set $\mathcal G=\{\mathrm{Init},\mathrm{Term},X^*,CX^*,CCX^*\}$ with input dits $K_{in}$ and output dits $K_{out}$, with $C_{\alpha,b}=C(q,u,n,k,K_\alpha\cap K_b)$ (or $\emptyset$ if $K_\alpha\cap K_b=\emptyset$) and $D_\alpha=\bigsqcup_{b\in[3]}(C_{\alpha,b},\mathrm{Enc},2^{[n]^u}|_{\ge\lambda_\alpha})$:
--   1. (Mending fault-detecting gadget) for every $\eta>1$ satisfying Lemma 2.5 ($\rho(u,n,d)=1/(un(n/d)^u)^\eta$) and every $\lambda_{run}\in[0,\bar\lambda_{run}]$, $\bar\lambda_{run}=\frac{\rho(u,n,n-16k+2)(n-16k+2)^{u-1}}{2^{10}u^2n^8}$, with $\lambda_{in}=\frac{(n-8k+1)^u}4$, $\lambda_{out}=\frac{16u^2n^4}{\rho(u,n,n-8k+1)}\lambda_{run}$, $\lambda_{det}=(u-1)^2n^4\lambda_{run}$, there are $T$, a set $N'$ and $E_{det,t}\subseteq N'$ with a mending fault-detecting gadget $(\mathcal R,(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out},\bigsqcup_t2^{E_{det,t}}|_{\ge\lambda_{det}})$ for $\bar{\mathcal R}(\cdot)$ using space $|N'|\le3(u+1)n^u$, time $T\le C_T\max(\bar T,1)u^4n^2\max(1,\log n)^2$ and gate set $\mathcal G$;
--   2. (Fault-tolerant gadget) for every $\lambda_{run}\in[0,\frac{n^{u-16}}{\eta_{Dec}\log(q)2^{u(u+16)}}]$, with $\lambda_{in}=(\frac{n-8k+1}8)^u$ and $\lambda_{out}=\eta_{Dec}2^{u(u+8)}n^3\log(q)\lambda_{run}$, there is a fault-tolerant gadget $(\mathcal R,(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out})$ for $\bar{\mathcal R}(\cdot)$ using space $|N'|\le3\eta_{Dec}\log(q)n^{u+1}$, time $T\le C_T\max(\bar T,1)u^4n^2\max(1,\log n)^2\log q$ and gate set $\mathcal G$.
--
--   Logarithms are base 2.
--
--   Differences from the source:
--   - correction: time T ≤ O(T̄ · u⁴n²(log n)²) (Item 1) and O(T̄ · u⁴n²(log n)²(log q)) (Item 2) → C_T · max(T̄, 1) · u⁴n²(log₂ n)² (· log₂ q); reason: boundary: at T̄ = 0 the literal bound forces T = 0, though R needs its Init/Term layers (Equation (30), p. 44), and with T = 0 an input error of weight in [λ_out, λ_in) is neither corrected nor detected; excluded: none, only T̄ = 0 changes
--   - reading: O(·) and "an absolute constant η_Dec" → ∃ C_T > 0, ∃ η_Dec ≥ 1 quantified before u, n, k, q; reason: absolute constants
--   - reading: rho(u,n,d) = 1/(un (n/d)^u)^eta for the absolute constant eta > 1 of Lemma 2.5 [Vid15] → binders (eta : R) (1 < eta) (TensorTestable eta), rho eta u n d; reason: Lemma 2.5 is quoted, not proved here; the statement holds for every eta > 1 for which the quoted bound holds, which contains the paper's eta
--   - correction: time bounds with the factor (log n)² → max(1, log₂ n)²; reason: boundary: at n = 1 (which forces k = 0, so every block code is the trivial code) the printed bound is 0 for every T̄, so T = 0, the run family (2^{N′}|≥λ_run)^{⊔0} is empty and no detector set exists; at λ_run = 0 the output family 2^{[n]^u}|≥0 contains ∅, so no output is a deviation while the empty input is one (λ_in = 2^u/4 > 0), and Items 1 and 2 fail; for n ≥ 2 the two bounds coincide; excluded: none
--   - encoding: u, n, k ∈ ℕ → n ≥ 1 (with u ≥ 4, 32k ≤ n); reason: at n = 0, ρ(u, 0, d) = 1/(0·…)^η and the division by n⁸ in λ̄_run are undefined, so the source statement has no meaning there
--   - reading: C(q, u, n, k, K) for every K ⊆ [k]^u, then every circuit R̄ → one code family K ↦ (C(K), Enc_K), fixed before R̄ and serving both items; reason: Items 1 and 2 are stated for the same codes
--   - encoding: prime power q ≥ n → every finite field F with n ≤ |F|; reason: same fields
--   - encoding: C_{α,b} = ∅ when K_α ∩ K_b = ∅; D_α = ⊔_b D_{α,b} → blockDCode: codeword dits (b, j) of the blocks with K_α ∩ K_b ≠ ∅, bad sets inside one block; reason: Definition 2.23; the trivial code has no dits
--   - encoding: [n, k, >= d]_q code (distance >= d) → linear code with a linear isomorphism Enc : F_q^K ~ C and DistAtLeast C d: every nonzero codeword has weight >= d; reason: same codes; the zero code is covered
--   - encoding: log → Real.logb 2; reason: logarithms are base 2 (Section 5.2, p. 55)
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: R uses gate set G (each layer a direct product of gates of G) → UsesGateSet allows identity gates in addition to G; reason: p. 16: every dit is acted on in every timestep, idling dits by identity gates; the paper's circuits for {Init, Term, CX^*} (e.g. R_A, Definition 2.12) idle dits
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Theorem 4.1, p. 36

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_f7.hex_f4.Def_AdvFaultPCP_Blocks

set_option autoImplicit false

namespace AdvFaultPCP

/-- Theorem 4.1 (arXiv:2608.16860v1, pp. 36-37). There are absolute constants `C_T > 0` (the
`O(·)` of the time bounds) and `η_Dec ≥ 1` such that: for every `u, n, k ∈ ℕ` with `u ≥ 4`,
`n ≥ 1`, `k ≤ n/32`, and every finite field `F_q` with `q ≥ n`, there is a family of
`[n^u, |K|, ≥ (n - 8k + 1)^u]_q` codes `C(q, u, n, k, K)`, `K ⊆ [k]^u`, with encoding maps
`Enc : F_q^K ≃ C(q, u, n, k, K)` (codeword dits `[n]^u`, message dits `K`), such that for every
circuit `R̄` on the `q`-ary dits `K_{[3]} = K_1 ⊔ K_2 ⊔ K_3`, `K_b = [k]^u`, using time `T̄` and
gate set `G = {Init, Term, X^*, CX^*, CCX^*}`, with input dits `K_in` and output dits `K_out`,
and with `D_α = ⊔_{b∈[3]} (C_{α,b}, Enc, 2^{[n]^u}|_{≥λ_α})`,
`C_{α,b} = C(q, u, n, k, K_α ∩ K_b)` (or the trivial code if `K_α ∩ K_b = ∅`):
1. (mending fault-detecting gadget) for every `η > 1` satisfying Lemma 2.5, with
   `ρ(u, n, d) = 1/(un (n/d)^u)^η`, every `λ_run ∈ [0, λ̄_run]`,
   `λ̄_run = ρ(u, n, n-16k+2) (n-16k+2)^{u-1} / (2^{10} u² n⁸)`, and
   `λ_in = (n-8k+1)^u/4`, `λ_out = 16u²n⁴/ρ(u, n, n-8k+1) · λ_run`, `λ_det = (u-1)² n⁴ λ_run`,
   there are `T`, a set `N'` and `E_{det,t} ⊆ N'` (`t ∈ [T]`) with a mending fault-detecting
   gadget `(R, (2^{N'}|_{≥λ_run})^{⊔T}, D_in, D_out, ⊔_t 2^{E_{det,t}}|_{≥λ_det})` for `R̄(·)` using
   space `|N'| ≤ 3(u+1)n^u`, time `T ≤ O(T̄ u⁴ n² (log n)²)` and gate set `G`;
2. (fault-tolerant gadget) for every `λ_run ∈ [0, n^{u-16} / (η_Dec log(q) 2^{u(u+16)})]`, with
   `λ_in = ((n-8k+1)/8)^u` and `λ_out = η_Dec 2^{u(u+8)} n³ log(q) λ_run`, there is a
   fault-tolerant gadget `(R, (2^{N'}|_{≥λ_run})^{⊔T}, D_in, D_out)` for `R̄(·)` using space
   `|N'| ≤ 3 η_Dec log(q) n^{u+1}`, time `T ≤ O(T̄ u⁴ n² (log n)² log q)` and gate set `G`.
Logarithms are base 2; `O(X)` is `C_T · X` with `T̄` replaced by `max(T̄, 1)` and `log n` by
`max(1, log n)` (equal for `n ≥ 2`). -/
theorem theorem_4_1 : ∃ CT : ℝ, 0 < CT ∧ ∃ etaDec : ℝ, 1 ≤ etaDec ∧
    ∀ (u n k : ℕ), 4 ≤ u → 1 ≤ n → 32 * k ≤ n →
    ∀ (F : Type) [Field F] [Fintype F], n ≤ Fintype.card F →
    ∃ (Code : Finset (Fin u → Fin k) → Submodule F ((Fin u → Fin n) → F))
      (Enc : ∀ K : Finset (Fin u → Fin k), (↥K → F) ≃ₗ[F] Code K),
      (∀ K, DistAtLeast (Code K) (((n - 8 * k + 1 : ℕ) : ℝ) ^ u)) ∧
      ∀ (Rb : Circuit F (Fin 3 × (Fin u → Fin k))) (Kin Kout : Finset (Fin 3 × (Fin u → Fin k))),
        UsesGateSet Rb (stdGates F) → Rb.act 0 = Kin → Rb.act Rb.T = Kout →
        -- Item 1: mending fault-detecting gadget
        (∀ η : ℝ, 1 < η → TensorTestable η → ∀ lamRun : ℝ, 0 ≤ lamRun →
          lamRun ≤ rho η u n (n - 16 * k + 2) * ((n - 16 * k + 2 : ℕ) : ℝ) ^ (u - 1) /
            (2 ^ 10 * (u : ℝ) ^ 2 * (n : ℝ) ^ 8) →
          ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N')
            (ein : {p : Fin 3 × (Fin u → Fin n) // (blockSet Kin p.1).Nonempty} → N')
            (eout : {p : Fin 3 × (Fin u → Fin n) // (blockSet Kout p.1).Nonempty} → N')
            (Edet : ℕ → Finset N'),
            UsesGateSet R (stdGates F) ∧ Fintype.card N' ≤ 3 * (u + 1) * n ^ u ∧
            (R.T : ℝ) ≤ CT * max (Rb.T : ℝ) 1 * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * (max 1 (Real.logb 2 n)) ^ 2 ∧
            IsFDGadget R ein eout (perStep (atLeast lamRun) R.T)
              (blockDCode Code Enc Kin (((n - 8 * k + 1 : ℕ) : ℝ) ^ u / 4))
              (blockDCode Code Enc Kout
                (16 * (u : ℝ) ^ 2 * (n : ℝ) ^ 4 / rho η u n (n - 8 * k + 1) * lamRun))
              (detFamily R.T Edet (((u : ℝ) - 1) ^ 2 * (n : ℝ) ^ 4 * lamRun))
              {Rb.evalFin Kin Kout} ∧
            IsMending R ein eout (perStep (atLeast lamRun) R.T)
              (blockDCode Code Enc Kout
                (16 * (u : ℝ) ^ 2 * (n : ℝ) ^ 4 / rho η u n (n - 8 * k + 1) * lamRun))
              (detFamily R.T Edet (((u : ℝ) - 1) ^ 2 * (n : ℝ) ^ 4 * lamRun))
              {Rb.evalFin Kin Kout}) ∧
        -- Item 2: fault-tolerant gadget
        (∀ lamRun : ℝ, 0 ≤ lamRun →
          lamRun ≤ (n : ℝ) ^ ((u : ℝ) - 16) /
            (etaDec * Real.logb 2 (Fintype.card F) * 2 ^ (u * (u + 16))) →
          ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N')
            (ein : {p : Fin 3 × (Fin u → Fin n) // (blockSet Kin p.1).Nonempty} → N')
            (eout : {p : Fin 3 × (Fin u → Fin n) // (blockSet Kout p.1).Nonempty} → N'),
            UsesGateSet R (stdGates F) ∧
            (Fintype.card N' : ℝ) ≤ 3 * etaDec * Real.logb 2 (Fintype.card F) * (n : ℝ) ^ (u + 1) ∧
            (R.T : ℝ) ≤ CT * max (Rb.T : ℝ) 1 * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * (max 1 (Real.logb 2 n)) ^ 2 *
              Real.logb 2 (Fintype.card F) ∧
            IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
              (blockDCode Code Enc Kin ((((n - 8 * k + 1 : ℕ) : ℝ) / 8) ^ u))
              (blockDCode Code Enc Kout
                (etaDec * 2 ^ (u * (u + 8)) * (n : ℝ) ^ 3 * Real.logb 2 (Fintype.card F) * lamRun))
              {Rb.evalFin Kin Kout}) := by sorry

end AdvFaultPCP
