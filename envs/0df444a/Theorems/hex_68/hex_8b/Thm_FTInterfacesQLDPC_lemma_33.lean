-- Prove2me | Theorems.hex_68.hex_8b.Thm_FTInterfacesQLDPC_lemma_33
-- name    : FTInterfacesQLDPC.lemma_33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:44.392272+00:00
-- url     : https://prove2.me/theorems/688b165e-17e4-58fa-9c3f-0a578c12ad4e
-- title:
--   Lemma 33 — the effective interface on one block (corrected: output sizes $n_{r'}$)
-- statement:
--   Assume the standing assumptions of Section 4. There are $\mu>0$ and $\delta_{\rm th}>0$ such that for every $0<\delta<\delta_{\rm th}$ there is a non-increasing function $\bar r(\bar\delta)>0$ of the target error rate $\bar\delta>0$ with the following property. For $r>r'\ge\bar r(\bar\delta)$ there is a circuit $\bar\Xi_{r,r'}$ (the effective interface on one block: $n_r$ qubits in, $2^{r-r'}$ blocks of $n_{r'}$ qubits out) such that for every reference $R$, every channel $\mathcal N$ on one block of $C_r$ and $R$ with $|\mathcal N|_{\rm red}\le\mu n_r$, and every choice of the fault channels,
--   $$(\tilde{\mathcal T}_{\bar\Xi_{r,r'}}\otimes\mathcal I[R])\circ\mathcal N\circ(\mathcal E_r\otimes\mathcal I[R])=\sum_{F\subseteq[2^{r-r'}]}\sum_{\omega\in\Omega_F}\Pr(F,\omega)\,\mathcal T_{F,\omega}\qquad(108),$$
--   $$\mathcal T_{F,\omega}=\Big(\big(\textstyle\bigotimes_{j\notin F}\mathcal I^{j}_{n_{r'}}\big)\otimes\mathcal Z_{F,\omega}\otimes\mathcal I[R]\Big)\circ\mathcal N_{F,\omega}\circ\Big(\big(\textstyle\bigotimes_{j\notin F}\mathcal E^{j}_{r'}\big)\otimes\mathcal E_{F,\omega}\otimes\mathcal I[R]\Big)\qquad(109),$$
--   where $\Omega_F$ is finite, $\Pr$ is a probability distribution, $\mathcal E_{F,\omega}$ is a channel from the $m_{r'}|F|$ logical qubits of the blocks in $F$ to a further system, $\mathcal Z_{F,\omega}$ a channel from that system to $n_{r'}|F|$ qubits, $\mathcal N_{F,\omega}$ a channel with reduced weight at most $\mu n_{r'}$ on each block $j\notin F$, and for every set $T$ of output blocks
--   $$\Pr(T\subseteq F)=\sum_{F\supseteq T}\sum_{\omega}\Pr(F,\omega)\le(2\bar\delta)^{|T|}\qquad(110).$$
--
--   The set $F$ of corrupted output blocks is thus local stochastic, which Lemma 31 assembles over all blocks.
--
--   Differences from the source:
--   - correction: Z_{F,ω} maps to m_{r'}|F| qubits; N_{F,ω} is controlled on blocks of n_r qubits → Z_{F,ω} maps to n_{r'}|F| qubits; N_{F,ω} has reduced weight ≤ μ n_{r'} on each block of n_{r'} qubits (i, j) ∉ F; reason: typos: the output blocks of the interface have n_{r'} qubits, as in eq. (109)'s left factor and in Lemma 31's eq. (74)
--   - reading: the noisy realization of the effective interface Ξ̄^i_{r,r'} (eq. (106)) → a circuit Ξ̄_{r,r'} (n_r qubits in, 2^{r−r'} blocks of n_{r'} out), chosen after r, r' and before the reference, gauge state and N; reason: the effective interface is a fixed construction from the Γ's and error-correction rounds; it does not depend on N
--   - reading: N on n_r qubits fixed before δ̄, r̄ and r → N quantified after r and r'; r̄ depends on δ only; reason: N acts on a block of C_r, so it can only be chosen once r is; r̄ comes from Lemma 34 and depends on δ, δ̄
--   - encoding: (109) without ⊗ I[R] on the left factor; E_{F,ω} into 'a larger system' → ⊗ I[R] on the left factor; E_{F,ω} into an arbitrary finite system Fin d; reason: the reference is untouched in every other equation; any system can be embedded in a larger one
--   - reading: Ω_F a finite set, Pr(F, ω) → Ω_F = Fin k_F, Pr ≥ 0 summing to 1; reason: Pr is a probability distribution on the pairs (F, ω)
--   - reading: E_r^{⊗h} with the gauge state η suppressed (eq. (49), arbitrary η) → a gauge state η_i for every block, the statement holds for all of them (quantified after the circuit wherever the statement has one); reason: eq. (49) leaves η arbitrary and the paper drops it from the notation; the proofs compose blocks encoded with different gauge states
--   - reading: output encodings E_{r'} with suppressed gauge state → some gauge states η' of the output blocks (existential, part of the right-hand side); reason: the right-hand side is produced by the interface, which prepares fresh gauge qubits of C_{r'} (p. 26); their state is not specified
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - reading: a finite gate set A with idle, computational-basis initialization and measurement, a universal unitary set (e.g. CNOT, H, T) and classically controlled versions → A = {idle (quantum or classical wire), |0⟩-preparation, Z-measurement, CNOT, H, T, classically controlled CNOT, H, T}; classical processing is built from these gates and is noisy like every location; reason: the paper names CNOT, H, T as its example and does not specify a noiseless classical co-processor (Defs. 10-11 make every location noisy)
--   - generalization: an efficient (polynomial-time) classical decoder → decoders computed by Boolean circuits over {AND, XOR, NOT, 1} of size at most A n_r^k + A; reason: a polynomial-time decoder has polynomial-size circuits, so the Lean hypothesis is implied by the paper's and the statement covers more; the construction only needs the decoding as a poly-size circuit
--   - reading: the decoder outputs a valid correction (residual equivalent to the identity) → the residual error commutes with the checks and acts trivially on the protected logical qubits (a stabilizer times a gauge operator); reason: Section 3.1 uses the subsystem code C_r with distance (46), so only the protected logical qubits must be restored
--   - reading: d_min^{(r)}, the minimum distance of the subsystem code → every Pauli commuting with the checks and acting non-trivially on the protected logical qubits has weight ≥ β n_r (dressed distance); reason: the paper does not define the subsystem distance beyond eq. (9); this is the standard notion and equals eq. (9) without gauge qubits
--   - encoding: m_r logical qubits teleported into 2^{r-r'} blocks of m_{r'} (B'_i consecutive, p. 25) → the binder hm : m_r = 2^{r-r'} m_{r'} and the consecutive split Fin m_r ≃ Fin 2^{r-r'} × Fin m_{r'}; reason: the equality follows from eq. (45); it is needed to name the split of the logical qubits
--   - encoding: a circuit with n-qubit input and m-qubit output → an IOCircuit: a circuit whose input and output wires are all quantum, with a labelling of them by the named qubit registers; reason: identifying the circuit's wires with the qubits of the blocks is part of specifying the circuit
--   - encoding: noise parameter δ < δ_th → 0 < δ < δ_th; reason: Def. 11 takes δ > 0
--   - encoding: a reference system R → any finite-dimensional R (a finite type indexing a basis); reason: all systems in the paper are finite-dimensional
-- source:
--   arXiv:2602.16948v2, Lemma 33, pp. 43-44

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

namespace FTInterfacesQLDPC

/-- Lemma 33 (arXiv:2602.16948v2, pp. 43–44), the effective interface `Ξ̄^i_{r,r'}` on one block
(corrected: `Z_{F,ω}` outputs `n_{r'}|F|` qubits and `N_{F,ω}` is controlled on blocks of `n_{r'}`
qubits). Under the standing assumptions of Section 4 there are `μ > 0` and a threshold
`δ_th > 0` such that for every `δ < δ_th` there is a non-increasing function `r̄(δ̄) > 0` of the
target error rate `δ̄ > 0` such that for `r > r' ≥ r̄(δ̄)` there is a circuit `Ξ̄_{r,r'}` (`n_r`
qubits in, `2^{r-r'}` blocks of `n_{r'}` qubits out) such that for every reference `R`, gauge state
`η`, channel `N` on one block of `C_r` with `|N|_red ≤ μ n_r` and every choice of the fault
channels: `(T̃_{Ξ̄} ⊗ I[R]) ∘ N ∘ (E_r ⊗ I[R]) = Σ_F Σ_{ω ∈ Ω_F} Pr(F, ω) T_{F,ω}` (eq. (108)), with
`T_{F,ω}` as in eq. (109) (`E_{F,ω}` a channel from the `m_{r'}|F|` logical qubits of the blocks in
`F` to a further system, `Z_{F,ω}` a channel from it to `n_{r'}|F|` qubits, `N_{F,ω}` of reduced
weight at most `μ n_{r'}` on each block `j ∉ F`), and `Pr(T ⊆ F) ≤ (2 δ̄)^{|T|}` for every set `T`
of output blocks (eq. (110)). -/
theorem lemma_33 (S : Setting) (hS : S.Holds) :
    ∃ μ δth : ℝ, 0 < μ ∧ 0 < δth ∧
      ∀ δ : ℝ, 0 < δ → δ < δth →
      ∃ rbar : ℝ → ℕ, (∀ δbar, 0 < δbar → 0 < rbar δbar) ∧ AntitoneOn rbar (Set.Ioi 0) ∧
      ∀ δbar : ℝ, 0 < δbar → ∀ r r' : ℕ, rbar δbar ≤ r' → r' < r →
      ∀ (hm : S.fam.m r = 2 ^ (r - r') * S.fam.m r'),
      ∃ Ξ : IOCircuit (Fin (S.fam.n r)) (Fin (2 ^ (r - r')) × Fin (S.fam.n r')),
      ∀ (R : Type) [Fintype R] [DecidableEq R]
        (η : Matrix (Qb (Fin (S.fam.code r).g)) (Qb (Fin (S.fam.code r).g)) ℂ)
        (N : Chan (Qb (Fin (S.fam.n r)) × R) (Qb (Fin (S.fam.n r)) × R)),
        IsDensity η → IsChannel N →
        ChanRedWeightLE (S.fam.code r) (Equiv.refl _) (μ * S.fam.n r) N →
        ∀ Z : Ξ.circ.Faults, Ξ.circ.ValidFaults Z →
        ∃ (k : Finset (Fin (2 ^ (r - r'))) → ℕ)
          (Pr : (F : Finset (Fin (2 ^ (r - r')))) → Fin (k F) → ℝ)
          (dL : (F : Finset (Fin (2 ^ (r - r')))) → Fin (k F) → ℕ)
          (EF : (F : Finset (Fin (2 ^ (r - r')))) → (ω : Fin (k F)) →
            Chan (Qb ({b // b ∈ F} × Fin (S.fam.m r'))) (Fin (dL F ω)))
          (NF : (F : Finset (Fin (2 ^ (r - r')))) → (ω : Fin (k F)) →
            Chan (Qb ({b // ¬ b ∈ F} × Fin (S.fam.n r')) × (Fin (dL F ω) × R))
              (Qb ({b // ¬ b ∈ F} × Fin (S.fam.n r')) × (Fin (dL F ω) × R)))
          (ZF : (F : Finset (Fin (2 ^ (r - r')))) → (ω : Fin (k F)) →
            Chan (Fin (dL F ω)) (Qb ({b // b ∈ F} × Fin (S.fam.n r'))))
          (η' : (F : Finset (Fin (2 ^ (r - r')))) → Fin (k F) →
            GaugeStates (S.fam.code r') {b // ¬ b ∈ F}),
          (∀ F ω, 0 ≤ Pr F ω) ∧ ∑ F, ∑ ω, Pr F ω = 1 ∧
          (∀ T : Finset (Fin (2 ^ (r - r'))),
            ∑ F ∈ Finset.univ.filter (fun F => T ⊆ F), ∑ ω, Pr F ω ≤ (2 * δbar) ^ T.card) ∧
          (∀ F ω, IsChannel (EF F ω) ∧ IsChannel (NF F ω) ∧
            UnifRedWeightLE (S.fam.code r') (μ * S.fam.n r') (NF F ω) ∧ IsChannel (ZF F ω) ∧
            (η' F ω).Valid) ∧
          withRef R (Ξ.io.noisy δ Z) ∘ N ∘ withRef R ((S.fam.code r).enc η) =
            fun ρ => ∑ F, ∑ ω, ((Pr F ω : ℝ) : ℂ) •
              (relabel R (splitBlocks (I := Fin (S.fam.n r')) (· ∈ F)).symm ∘
                reindexChan (sumRefEquivR _ _ R).symm ∘
                tensorChan id (withRef R (ZF F ω)) ∘ NF F ω ∘
                tensorChan (encBlocks (S.fam.code r') (η' F ω)) (withRef R (EF F ω)) ∘
                reindexChan (sumRefEquivR _ _ R) ∘
                relabel R (splitBlocks (I := Fin (S.fam.m r')) (· ∈ F)) ∘
                relabel R (levelSplit S.fam r r' hm)) ρ := by sorry

end FTInterfacesQLDPC
