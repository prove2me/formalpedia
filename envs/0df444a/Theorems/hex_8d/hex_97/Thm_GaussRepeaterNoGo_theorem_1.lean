-- Prove2me | Theorems.hex_8d.hex_97.Thm_GaussRepeaterNoGo_theorem_1
-- name    : GaussRepeaterNoGo.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:33.30267+00:00
-- url     : https://prove2.me/theorems/8d975803-e8df-55f6-9f98-c2eb7fad50ee
-- title:
--   Theorem 1 — no-go theorem for Gaussian repeater chains: $Q(\mathcal R_\eta)\le Q(\mathcal A_\eta)$
-- statement:
--   For every number $N$ of modes, every number $r=s+1\ge1$ of repeater nodes and all segment transmissivities $\gamma_1,\dots,\gamma_{r+1}\in[0,1]$ with $\eta=\gamma_1\cdots\gamma_{r+1}$ ($\eta=0$ and $\eta=1$ included): every Gaussian repeater chain $\mathcal R_\eta:A\to BM$ — Gaussian link states sent through $\mathcal A_{\gamma_2},\dots,\mathcal A_{\gamma_r}$, the input received at node $1$ through $\mathcal A_{\gamma_1}$, Gaussian operations including homodyne measurements and feedforward at every node, arbitrary classical communication among the nodes, the output sent from node $r$ through $\mathcal A_{\gamma_{r+1}}$, every classical record delivered to the receiver in $M$ — has quantum capacity $Q(\mathcal R_\eta)\le Q(\mathcal A_\eta)$, where $\mathcal A_\eta$ is the $N$-mode pure-loss channel. Capacities are operational, in qubits per use, with unconstrained input energy, and take values in $[0,\infty]$.
--
--   Differences from the source:
--   - generalization: the nodes run a GLOCC protocol on the link systems, then node 1 teleports A′ to node r using the resulting entanglement → one Gaussian LOCC stage P₂ among all nodes in which node 1 holds A′ alongside its link systems (contains every GLOCC on the links followed by any Gaussian teleportation); reason: the paper's argument covers it: per branch, the reference A and A′ (through A_γ1) form one more link, so Lemma 6 for the separable branch map gives (γ1⋯γr)⁻¹-extendibility of A and node r's output, after which Lemma 3, Lemma 5 and the bottleneck step apply as in the proof; specialising P₂ to GLOCC then teleportation gives the paper's class
--   - encoding: Gaussian operations with ancillas, discarded modes and varying numbers of modes; link states on any numbers of modes → fixed mode sets (N input modes, L working modes per node, M link modes per link), unused modes held in the vacuum, a measured mode reset to the vacuum; reason: vacuum modes can be prepared locally by any node, so padding changes no instance
--   - encoding: homodyne (and heterodyne) measurements, classical outcomes and classical randomness, register M → homodyne detection of a position quadrature with outcome in ℝ, records z ∈ ℝ^K (Lebesgue reference measure), other quadratures and heterodyne via Gaussian unitaries and ancillas, randomness from measured vacuum modes; reason: these generate the paper's measurements; continuous records are kept, not discretised
--   - reading: quantum capacity Q(R_η) of R_η : A → BM (p. 1: ultimate rate of reliable transmission over many uses, unconstrained input energy) → operational capacity in qubits (log₂), entanglement-fidelity codes with no energy constraint, decoders depending on the whole record string, value in [0, ∞]; R_η required to be an instrument (measurable records); reason: the paper does not define the capacity of a channel with classical output; giving M to the receiver is its R_η : A → BM, and entanglement and minimum fidelity give the same rate
--   - encoding: r repeater nodes, γ_1, …, γ_{r+1} → r = s + 1 for s : ℕ, γ : Fin (s+2) → ℝ, η = ∏ γ k; reason: index shift; every r ≥ 1 is covered
-- source:
--   arXiv:2606.05097v2, Theorem 1, p. 3

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo

/-- arXiv:2606.05097v2, Theorem 1 (No-Go theorem for Gaussian repeater chain), p. 3: the quantum
capacity of a Gaussian repeater chain `R_η` is upper bounded by that of the attenuation channel
`A_η`, `Q(R_η) ≤ Q(A_η)`. For every number `N` of modes, every number `r = s + 1 ≥ 1` of
repeater nodes, all segment transmissivities `γ_1, …, γ_{r+1} ∈ [0, 1]` with
`η = γ_1 ⋯ γ_{r+1}`, and every Gaussian repeater chain `R` (Gaussian operations including
homodyne measurements at the nodes, arbitrary classical communication, every classical record
delivered to the receiver); `A` is the `N`-mode pure-loss channel `A_η`. Capacities are
operational, in qubits per use, with unconstrained input energy, valued in `[0, ∞]`. -/
theorem theorem_1 (N s : ℕ) (γ : Fin (s + 2) → ℝ) (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1)
    (K : ℕ) (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsPureLoss N (∏ k, γ k) A) :
    quantumCapacity R ≤ quantumCapacity (fun _ : Fin 0 → ℝ => A) := by sorry

end GaussRepeaterNoGo
