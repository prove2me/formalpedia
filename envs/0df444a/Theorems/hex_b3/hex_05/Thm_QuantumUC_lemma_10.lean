-- Prove2me | Theorems.hex_b3.hex_05.Thm_QuantumUC_lemma_10
-- name    : QuantumUC.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:42.690269+00:00
-- url     : https://prove2.me/theorems/b305a553-1b92-5fad-872f-e2d1de6a6999
-- title:
--   Lemma 10 — reflexivity and transitivity of quantum-UC emulation, statistical and computational (corrected: transitivity for $parties_\pi\subseteq parties_\rho$)
-- statement:
--   For all protocols $\pi,\rho,\sigma$: $\pi$ statistically quantum-UC-emulates $\pi$; if $parties_\pi\subseteq parties_\rho$, $\pi$ statistically quantum-UC-emulates $\rho$ and $\rho$ statistically quantum-UC-emulates $\sigma$, then $\pi$ statistically quantum-UC-emulates $\sigma$; and the same two statements for computational quantum-UC emulation (Definitions 3, 4).
--
--   Differences from the source:
--   - encoding: Hilbert spaces C^N with N countable, density operators P(H), superoperators = completely positive trace-preserving maps (p. 10) → operators as coefficient arrays Matrix N N ℂ; densities = published IsDensity; superoperators = published IsTraceClassChannel (linear on trace class, every finite ampliation maps density operators to density operators); reason: same objects: complete positivity is n-positivity for every finite n, and a CPTP map on P(H) extends uniquely to a linear map on trace class; no finite-dimensional cutoff
--   - encoding: network = set of machines with pairwise distinct identities, H_N = H_class ⊗ H_quant ⊗ ⨂_{id ∈ ids_N} H_state_id (p. 11) → Network := Str → Option MachineOp (machine by identity); basis labels of H_N are (class, quant, local state of every identity); reason: identities without a machine are never activated, their registers stay ε, so the execution and Pr[Exec_N(k,z)=1] are the paper's
--   - reading: network execution (p. 11) does not say what happens on an unparsable H_class content or a message to an identity without machine; corruption party (p. 12) on an unparsable content → nobody is activated and the post-step check resets H_class to (ε, environment, ε), H_quant to ε; the corruption party writes ε; reason: the paper's own reset rule for ill-formed messages; these contents never occur in executions of well-formed machines
--   - encoding: keywords are fixed but arbitrary distinct non-empty words; (id_sender, id_rcpt, m) is a bitstring (pp. 9, 11) → keyword n is 1^{n+1}; tuples of bitstrings are encoded by the injective prefix-free code tup (each bit doubled, components terminated by 01); reason: every statement is invariant under renaming the keywords and under changing the injective message encoding
--   - reading: quantum-polynomial-time: a uniform sequence of quantum circuits C_k implements E^(k) (p. 11, footnote 6) → IsQPT: a published poly-time generator writes, on (1^k, 1^L), a circuit over a finite universal gate set (published IsUniversalGateSet) that, with the registers encoded into L+1 qubits each, implements E^(k) on every density operator supported on register contents of length ≤ L; reason: a circuit acts on finitely many qubits while the registers are unbounded; this is polynomial time in k and in the length of the register contents, which makes Adv_dummy (forwarding messages of any length) quantum-polynomial-time as the paper asserts (p. 15)
--   - encoding: machines have superoperators as transition operators; protocols are sets of machines without the identities environment, adversary (pp. 11-12) → MachineOp := ℕ → Superop with the predicate IsMachine (quantified for Adv, Sim, Z) and IsProtocol (a hypothesis on given protocols); reason: Lean keeps the data and the validity conditions separate; the quantifiers range over exactly the machines of the paper
--   - correction: transitivity for all protocols π, ρ, σ → transitivity under parties_π ⊆ parties_ρ; reason: with unrelated party sets it is false: ρ's emulation of σ only covers C ⊆ parties_ρ, while π's corruption sets may corrupt a machine that is not a party of ρ (counterexample in DISPROOF.md); the paper's proof applies ρ's emulation with C ⊆ parties_π, and in every use (ρ_F, σ^π vs σ^ρ) the party sets agree
-- source:
--   arXiv:0910.2912v1, Lemma 10, p. 14

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

/-- arXiv:0910.2912v1, **Lemma 10** (Reflexivity, transitivity), p. 14: `π` quantum-UC-emulates `π`;
if `π` quantum-UC-emulates `ρ` and `ρ` quantum-UC-emulates `σ`, then `π` quantum-UC-emulates `σ`;
both for statistical (Definition 3) and computational (Definition 4) quantum-UC-security.
Correction: transitivity is stated for `parties_π ⊆ parties_ρ` (see the item's differences). -/
theorem lemma_10 :
    (∀ π : Protocol, StatQuantumUCEmulates π π) ∧
    (∀ π ρ σ : Protocol, π.parties ⊆ ρ.parties →
      StatQuantumUCEmulates π ρ → StatQuantumUCEmulates ρ σ → StatQuantumUCEmulates π σ) ∧
    (∀ π : Protocol, CompQuantumUCEmulates π π) ∧
    (∀ π ρ σ : Protocol, π.parties ⊆ ρ.parties →
      CompQuantumUCEmulates π ρ → CompQuantumUCEmulates ρ σ → CompQuantumUCEmulates π σ) := by sorry

end QuantumUC
