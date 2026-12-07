-- Prove2me | Theorems.hex_b7.hex_4a.Thm_FTInterfacesQLDPC_lemma_26
-- name    : FTInterfacesQLDPC.lemma_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:51.302873+00:00
-- url     : https://prove2.me/theorems/b74adce4-8036-5880-87f4-01c79bf4e6dc
-- title:
--   Lemma 26 — partial decoding interface $\Gamma_{r,r'}$
-- statement:
--   Assume the standing assumptions of Section 4. For every bound $D$ there are polynomials $p_1,p_2,p_3$, constants $\mu,\theta,\lambda,d,c,c'>0$ and a threshold $\delta_{\rm th}>0$ with the following property. Let $r>r'>1$ with $r-r'\le D$, let $R$ be a reference system, and let $\mathcal N$ be a channel on one block of $C_r$ and $R$ with $|\mathcal N|_{\rm red}\le\mu n_r$. Then for every positive integer $k$ there is a circuit $\Gamma_{r,r'}$ with $n_r$-qubit input and $2^{r-r'}n_{r'}$-qubit output (that is, $2^{r-r'}$ blocks of $C_{r'}$), working on fewer than $\theta m_rp_1(m_r)$ qubits and of depth smaller than $d\,p_2(m_r)$, such that for every $0<\delta<\delta_{\rm th}$ and every choice of the fault channels
--   $$(\tilde{\mathcal T}_{\Gamma_{r,r'}}\otimes\mathcal I[R])\circ\mathcal N\circ(\mathcal E_r\otimes\mathcal I[R])=(1-\tau_r)\,\mathcal N'\circ\Big(\big(\textstyle\bigotimes_{i\in[2^{r-r'}]}\mathcal E^i_{r'}\big)\otimes\mathcal I[R]\Big)+\tau_r\,(\mathcal Z_{r\to r'}\otimes\mathcal I[R])\circ\mathcal N\circ(\mathcal E_r\otimes\mathcal I[R])$$
--   (eq. (56)), where $\mathcal N'$ is a channel with reduced weight at most $\mu n_{r'}$ on each output block, $\tau_r\in[0,1]$ satisfies
--   $$\tau_r\le\lambda\,p_3(m_{r'})\,(c\delta)^{c'm_{r'}}\qquad(57),$$
--   and $\mathcal Z_{r\to r'}$ is a channel from $n_r$ to $2^{r-r'}n_{r'}$ qubits. The $m_r=2^{r-r'}m_{r'}$ logical qubits are divided into consecutive groups of $m_{r'}$, one per output block.
--
--   Either the interface fails entirely (probability $\tau_r$), or the encoded information is moved into $2^{r-r'}$ smaller code blocks with a constant fraction of errors.
--
--   Differences from the source:
--   - encoding: r − r' = O(1) → for every bound D there are constants (depending on D) such that the claim holds for all r > r' > 1 with r − r' ≤ D; reason: the proof absorbs 2^{r−r'} + 1 and poly(m_r) = O(poly(m_{r'})) into the constants (p. 30, eqs. (66)-(67))
--   - reading: E_r^{⊗h} with the gauge state η suppressed (eq. (49), arbitrary η) → a gauge state η_i for every block, the statement holds for all of them (quantified after the circuit wherever the statement has one); reason: eq. (49) leaves η arbitrary and the paper drops it from the notation; the proofs compose blocks encoded with different gauge states
--   - reading: output encodings E_{r'} with suppressed gauge state → some gauge states η' of the output blocks (existential, part of the right-hand side); reason: the right-hand side is produced by the interface, which prepares fresh gauge qubits of C_{r'} (p. 26); their state is not specified
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - reading: a finite gate set A with idle, computational-basis initialization and measurement, a universal unitary set (e.g. CNOT, H, T) and classically controlled versions → A = {idle (quantum or classical wire), |0⟩-preparation, Z-measurement, CNOT, H, T, classically controlled CNOT, H, T}; classical processing is built from these gates and is noisy like every location; reason: the paper names CNOT, H, T as its example and does not specify a noiseless classical co-processor (Defs. 10-11 make every location noisy)
--   - generalization: an efficient (polynomial-time) classical decoder → decoders computed by Boolean circuits over {AND, XOR, NOT, 1} of size at most A n_r^k + A; reason: a polynomial-time decoder has polynomial-size circuits, so the Lean hypothesis is implied by the paper's and the statement covers more; the construction only needs the decoding as a poly-size circuit
--   - reading: the decoder outputs a valid correction (residual equivalent to the identity) → the residual error commutes with the checks and acts trivially on the protected logical qubits (a stabilizer times a gauge operator); reason: Section 3.1 uses the subsystem code C_r with distance (46), so only the protected logical qubits must be restored
--   - reading: d_min^{(r)}, the minimum distance of the subsystem code → every Pauli commuting with the checks and acting non-trivially on the protected logical qubits has weight ≥ β n_r (dressed distance); reason: the paper does not define the subsystem distance beyond eq. (9); this is the standard notion and equals eq. (9) without gauge qubits
--   - encoding: m_r logical qubits teleported into 2^{r-r'} blocks of m_{r'} (B'_i consecutive, p. 25) → the binder hm : m_r = 2^{r-r'} m_{r'} and the consecutive split Fin m_r ≃ Fin 2^{r-r'} × Fin m_{r'}; reason: the equality follows from eq. (45); it is needed to name the split of the logical qubits
--   - encoding: a circuit with n-qubit input and m-qubit output → an IOCircuit: a circuit whose input and output wires are all quantum, with a labelling of them by the named qubit registers; reason: identifying the circuit's wires with the qubits of the blocks is part of specifying the circuit
--   - encoding: τ an error probability → 0 ≤ τ ≤ 1; reason: τ weighs a convex mixture of channels
--   - encoding: noise parameter δ < δ_th → 0 < δ < δ_th; reason: Def. 11 takes δ > 0
--   - encoding: a reference system R → any finite-dimensional R (a finite type indexing a basis); reason: all systems in the paper are finite-dimensional
-- source:
--   arXiv:2602.16948v2, Lemma 26, pp. 23-24

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

namespace FTInterfacesQLDPC

/-- Lemma 26 (arXiv:2602.16948v2, pp. 23–24), partial decoding interface `Γ_{r,r'}`. Under the
standing assumptions of Section 4, for every bound `D` on `r - r'` (the paper's `r - r' = O(1)`)
there are polynomials `p₁, p₂, p₃`, constants `μ, θ, λ, d, c, c' > 0` and a threshold `δ_th > 0`
such that: for `r > r' > 1` with `r - r' ≤ D`, every reference `R` and channel
`N` on one block of `C_r` with `|N|_red ≤ μ n_r`, and every positive integer `k`, there is a
circuit `Γ_{r,r'}` with `n_r`-qubit input and `2^{r-r'} n_{r'}`-qubit output (`2^{r-r'}` blocks of
`C_{r'}`), on fewer than `θ m_r p₁(m_r)` qubits and of depth smaller than `d p₂(m_r)`, such that
for every gauge state `η` of the input block, every `δ < δ_th` and every choice of the fault channels,
`(T̃_Γ ⊗ I[R]) ∘ N ∘ (E_r ⊗ I[R]) = (1 - τ_r) N' ∘ ((⊗_i E^i_{r'}) ⊗ I[R]) +
τ_r (Z_{r→r'} ⊗ I[R]) ∘ N ∘ (E_r ⊗ I[R])` (eq. (56)) with `N'` of reduced weight at most
`μ n_{r'}` on each output block, `τ_r ∈ [0,1]`, `τ_r ≤ λ p₃(m_{r'}) (c δ)^{c' m_{r'}}` (eq. (57)),
and `Z_{r→r'}` a channel from `n_r` to `2^{r-r'} n_{r'}` qubits. The `m_r = 2^{r-r'} m_{r'}`
logical qubits are split into consecutive groups of `m_{r'}`, one per output block (p. 25). -/
theorem lemma_26 (S : Setting) (hS : S.Holds) :
    ∀ D : ℕ, ∃ (p₁ p₂ p₃ : Polynomial ℝ) (μ θ lam d c c' δth : ℝ),
      0 < μ ∧ 0 < θ ∧ 0 < lam ∧ 0 < d ∧ 0 < c ∧ 0 < c' ∧ 0 < δth ∧
      ∀ r r' : ℕ, 1 < r' → r' < r → r - r' ≤ D →
      ∀ (hm : S.fam.m r = 2 ^ (r - r') * S.fam.m r'),
      ∀ (R : Type) [Fintype R] [DecidableEq R]
        (N : Chan (Qb (Fin (S.fam.n r)) × R) (Qb (Fin (S.fam.n r)) × R)),
        IsChannel N →
        ChanRedWeightLE (S.fam.code r) (Equiv.refl _) (μ * S.fam.n r) N →
      ∀ k : ℕ, 0 < k →
      ∃ Γ : IOCircuit (Fin (S.fam.n r)) (Fin (2 ^ (r - r')) × Fin (S.fam.n r')),
        (Γ.circ.qubitCount : ℝ) < θ * S.fam.m r * p₁.eval (S.fam.m r : ℝ) ∧
        (Γ.circ.d : ℝ) < d * p₂.eval (S.fam.m r : ℝ) ∧
        ∀ η : Matrix (Qb (Fin (S.fam.code r).g)) (Qb (Fin (S.fam.code r).g)) ℂ, IsDensity η →
        ∀ δ : ℝ, 0 < δ → δ < δth → ∀ Z : Γ.circ.Faults, Γ.circ.ValidFaults Z →
        ∃ (τ : ℝ)
          (N' : Chan (Qb (Fin (2 ^ (r - r')) × Fin (S.fam.n r')) × R)
            (Qb (Fin (2 ^ (r - r')) × Fin (S.fam.n r')) × R))
          (η' : GaugeStates (S.fam.code r') (Fin (2 ^ (r - r'))))
          (Zc : Chan (Qb (Fin (S.fam.n r))) (Qb (Fin (2 ^ (r - r')) × Fin (S.fam.n r')))),
          0 ≤ τ ∧ τ ≤ 1 ∧
          τ ≤ lam * p₃.eval (S.fam.m r' : ℝ) * (c * δ) ^ (c' * S.fam.m r') ∧
          IsChannel N' ∧ UnifRedWeightLE (S.fam.code r') (μ * S.fam.n r') N' ∧ η'.Valid ∧
          IsChannel Zc ∧
          withRef R (Γ.io.noisy δ Z) ∘ N ∘ withRef R ((S.fam.code r).enc η) =
            mix τ
              (N' ∘ withRef R (encBlocks (S.fam.code r') η' ∘
                reindexChan (Equiv.arrowCongr (levelSplit S.fam r r' hm) (Equiv.refl (ZMod 2)))))
              (withRef R Zc ∘ N ∘ withRef R ((S.fam.code r).enc η)) := by sorry

end FTInterfacesQLDPC
