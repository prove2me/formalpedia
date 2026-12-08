-- Prove2me | Theorems.hex_50.hex_26.Thm_QuantumUC_lemma_12
-- name    : QuantumUC.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:46.407108+00:00
-- url     : https://prove2.me/theorems/50264ca1-6f1f-5c00-900b-8ab70e7be72f
-- title:
--   Lemma 12 — completeness of the dummy-adversary, statistical and computational
-- statement:
--   For protocols $\pi,\rho$: (statistical) if for every $C\subseteq parties_\pi$ there is a quantum-polynomial-time simulator `Sim` such that for every environment `Z`, $\pi^C\cup\{Adv_{dummy},Z\}$ and $\rho^C\cup\{Sim,Z\}$ are indistinguishable, then $\pi$ statistically quantum-UC-emulates $\rho$; (computational) if for every $C$ there is a QPT `Sim` such that this holds for every QPT `Z`, then $\pi$ computationally quantum-UC-emulates $\rho$.
--
--   Differences from the source:
--   - encoding: Hilbert spaces C^N with N countable, density operators P(H), superoperators = completely positive trace-preserving maps (p. 10) → operators as coefficient arrays Matrix N N ℂ; densities = published IsDensity; superoperators = published IsTraceClassChannel (linear on trace class, every finite ampliation maps density operators to density operators); reason: same objects: complete positivity is n-positivity for every finite n, and a CPTP map on P(H) extends uniquely to a linear map on trace class; no finite-dimensional cutoff
--   - encoding: network = set of machines with pairwise distinct identities, H_N = H_class ⊗ H_quant ⊗ ⨂_{id ∈ ids_N} H_state_id (p. 11) → Network := Str → Option MachineOp (machine by identity); basis labels of H_N are (class, quant, local state of every identity); reason: identities without a machine are never activated, their registers stay ε, so the execution and Pr[Exec_N(k,z)=1] are the paper's
--   - reading: network execution (p. 11) does not say what happens on an unparsable H_class content or a message to an identity without machine; corruption party (p. 12) on an unparsable content → nobody is activated and the post-step check resets H_class to (ε, environment, ε), H_quant to ε; the corruption party writes ε; reason: the paper's own reset rule for ill-formed messages; these contents never occur in executions of well-formed machines
--   - encoding: keywords are fixed but arbitrary distinct non-empty words; (id_sender, id_rcpt, m) is a bitstring (pp. 9, 11) → keyword n is 1^{n+1}; tuples of bitstrings are encoded by the injective prefix-free code tup (each bit doubled, components terminated by 01); reason: every statement is invariant under renaming the keywords and under changing the injective message encoding
--   - reading: quantum-polynomial-time: a uniform sequence of quantum circuits C_k implements E^(k) (p. 11, footnote 6) → IsQPT: a published poly-time generator writes, on (1^k, 1^L), a circuit over a finite universal gate set (published IsUniversalGateSet) that, with the registers encoded into L+1 qubits each, implements E^(k) on every density operator supported on register contents of length ≤ L; reason: a circuit acts on finitely many qubits while the registers are unbounded; this is polynomial time in k and in the length of the register contents, which makes Adv_dummy (forwarding messages of any length) quantum-polynomial-time as the paper asserts (p. 15)
--   - encoding: machines have superoperators as transition operators; protocols are sets of machines without the identities environment, adversary (pp. 11-12) → MachineOp := ℕ → Superop with the predicate IsMachine (quantified for Adv, Sim, Z) and IsProtocol (a hypothesis on given protocols); reason: Lean keeps the data and the validity conditions separate; the quantifiers range over exactly the machines of the paper
--   - reading: 'π quantum-UC-emulates ρ with respect to the dummy-adversary (instead of quantifying over all adversaries Adv, we fix Adv := Adv_dummy)' → Definition 3 (resp. 4) with Adv := advDummy, the simulator required to be QPT; reason: Adv_dummy is quantum-polynomial-time (p. 15), so Definition 3's 'if Adv is QPT, so is Sim' becomes 'Sim is QPT'; the proof uses it ('Since Adv_dummy is QPT, so is Sim′')
-- source:
--   arXiv:0910.2912v1, Lemma 12, p. 14

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

/-- arXiv:0910.2912v1, **Lemma 12** (Completeness of the dummy-adversary), p. 14: if `π`
quantum-UC-emulates `ρ` with respect to the dummy-adversary (Definition 3, resp. 4, with
`Adv := Adv_dummy`), then `π` quantum-UC-emulates `ρ`; statistical and computational. -/
theorem lemma_12 (π ρ : Protocol) (hπ : IsProtocol π) (hρ : IsProtocol ρ) :
    ((∀ C : Set Str, C ⊆ π.parties →
        ∃ Sim : MachineOp, IsMachine Sim ∧ IsQPT Sim ∧
          ∀ Z : MachineOp, IsMachine Z → Indist (execNet π C advDummy Z) (execNet ρ C Sim Z)) →
      StatQuantumUCEmulates π ρ) ∧
    ((∀ C : Set Str, C ⊆ π.parties →
        ∃ Sim : MachineOp, IsMachine Sim ∧ IsQPT Sim ∧
          ∀ Z : MachineOp, IsMachine Z → IsQPT Z →
            Indist (execNet π C advDummy Z) (execNet ρ C Sim Z)) →
      CompQuantumUCEmulates π ρ) := by sorry

end QuantumUC
