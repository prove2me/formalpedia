-- Prove2me | Theorems.hex_a9.hex_23.Thm_QuantumUC_theorem_27
-- name    : QuantumUC.theorem_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:55.276834+00:00
-- url     : https://prove2.me/theorems/a9232e8d-d6ac-5a5b-9f77-ee322f751a35
-- title:
--   Theorem 27 — $\pi_{QOT}$ statistically quantum-UC-emulates $F^{A\to B,\ell}_{OT}$ (corrected: footnote-12 interface, honest outputs, Alice of $\pi_{QOT}$ without output, typos, poly parameters)
-- statement:
--   Let $0<\alpha<1$ and $0<\lambda<1/4$ be constants, $m(k)=\lceil n(k)/(1-\alpha)\rceil$, $\ell(k)=\lfloor\lambda n(k)\rfloor$, $n$ growing at least linearly in $k$, $n,m,\ell$ computable in polynomial time, $H$ an efficient family of universal hash functions from $n(k)$ to $\ell(k)$ bits. Then the protocol $\pi_{QOT}$ (Definition 21) statistically quantum-UC-emulates $F^{A\to B,\ell}_{OT}$.
--
--   Differences from the source:
--   - encoding: Hilbert spaces C^N with N countable, density operators P(H), superoperators = completely positive trace-preserving maps (p. 10) → operators as coefficient arrays Matrix N N ℂ; densities = published IsDensity; superoperators = published IsTraceClassChannel (linear on trace class, every finite ampliation maps density operators to density operators); reason: same objects: complete positivity is n-positivity for every finite n, and a CPTP map on P(H) extends uniquely to a linear map on trace class; no finite-dimensional cutoff
--   - encoding: network = set of machines with pairwise distinct identities, H_N = H_class ⊗ H_quant ⊗ ⨂_{id ∈ ids_N} H_state_id (p. 11) → Network := Str → Option MachineOp (machine by identity); basis labels of H_N are (class, quant, local state of every identity); reason: identities without a machine are never activated, their registers stay ε, so the execution and Pr[Exec_N(k,z)=1] are the paper's
--   - reading: network execution (p. 11) does not say what happens on an unparsable H_class content or a message to an identity without machine; corruption party (p. 12) on an unparsable content → nobody is activated and the post-step check resets H_class to (ε, environment, ε), H_quant to ε; the corruption party writes ε; reason: the paper's own reset rule for ill-formed messages; these contents never occur in executions of well-formed machines
--   - encoding: keywords are fixed but arbitrary distinct non-empty words; (id_sender, id_rcpt, m) is a bitstring (pp. 9, 11) → keyword n is 1^{n+1}; tuples of bitstrings are encoded by the injective prefix-free code tup (each bit doubled, components terminated by 01); reason: every statement is invariant under renaming the keywords and under changing the injective message encoding
--   - reading: quantum-polynomial-time: a uniform sequence of quantum circuits C_k implements E^(k) (p. 11, footnote 6) → IsQPT: a published poly-time generator writes, on (1^k, 1^L), a circuit over a finite universal gate set (published IsUniversalGateSet) that, with the registers encoded into L+1 qubits each, implements E^(k) on every density operator supported on register contents of length ≤ L; reason: a circuit acts on finitely many qubits while the registers are unbounded; this is polynomial time in k and in the length of the register contents, which makes Adv_dummy (forwarding messages of any length) quantum-polynomial-time as the paper asserts (p. 15)
--   - encoding: machines have superoperators as transition operators; protocols are sets of machines without the identities environment, adversary (pp. 11-12) → MachineOp := ℕ → Superop with the predicate IsMachine (quantified for Adv, Sim, Z) and IsProtocol (a hypothesis on given protocols); reason: Lean keeps the data and the validity conditions separate; the quantifiers range over exactly the machines of the paper
--   - correction: Definitions 8, 9 (F_OT, F_ROT) as printed: F_ROT 'sends (s0, s1) to A and s := s_c to B' in one activation; F_OT gives no notice of inputs → F_OT, F_ROT are the printed cores inside the footnote-12 interface (ipsFunc): the adversary is told the length of every input and of every output and delivers each output; when no party is corrupted a party can moreover fetch its queued output, so outputs are guaranteed in the honest execution; reason: the model allows one outgoing message per activation (p. 11), so the printed F_ROT is not a machine; with the printed F_OT no simulator learns when honest Bob has his input, which the adversary sees through Bob's messages (corrupted Alice); the paper's own interface for functionalities, footnote 12 (p. 27), repairs both. Evidence and the counterexample: DISPROOF.md. Moderation: with the bare footnote-12 interface the adversary could withhold the outputs even when nobody is corrupted, while the printed functionalities send them; the fetch keeps the honest case as printed (non-trivial protocols, CLOS02; DISPROOF.md §4). Excluded cases: none
--   - reading: F_ROT behaves differently 'if A is corrupted' (Definition 9) → a Functionality has a machine for every corruption set C; ρ_F for C contains F(C) (idealProto π F C), and StatEmulatesFor C π (idealProto π F) is Definition 3 for C with this ideal protocol; reason: a machine of the model cannot observe corruption, so the corruption-dependent functionality is indexed by C
--   - reading: dummy-party (Definition 5) on a message that is neither (environment, id_P, m) nor (id_F, id_P, m) → sends nothing (ε); reason: Definition 5 does not cover it; sending nothing returns control to the environment, as in the dummy-adversary's absence
--   - reading: Figure 4 lists steps without scheduling; one message per activation (p. 11) → otProto: Bob starts on his input c by sending start and chooses θ̃^B then; commitments and openings one instance at a time, each acknowledged by Alice, ended by commitDone/openDone; Alice aborts (sends nothing ever after) if commitments or openings are missing; after Step 10 Alice outputs (s0, s1) at her next activation and then ignores everything; messages not fitting the current step are ignored; Bob accepts the Step-10 message only with keys of the key length and m_i, t_i ∈ {0,1}^{ℓ(k)}; reason: the steps of Figure 4 in an order realizable in the model; the honest message flow is that of Figure 4
--   - correction: Figure 4, Step 10: 'm_i := s_i ⊕ f_i(x^A|_{I_i}) for i = 1, 2' → for i = 0, 1; reason: typo: Steps 9-11 use I_0, I_1, f_0, f_1, m_0, m_1 (no index 2 exists)
--   - correction: Section 1.7: 'x|_I denote the sequence x restricted to the indices i ∈ T' → restrictTo I x: the bits of x at the indices i ∈ I; reason: typo: T is not bound in the definition of x|_I
--   - reading: Step 4 'a set T of size m − n', Step 10 'chooses s_0, s_1 and f_0, f_1 ∈ F', Step 6 check → T uniform among the (m − n)-subsets; s_i uniform; f_i = a uniform key of F; Step 6: x̃^A_i = x̃^B_i for every i ∈ T with θ̃^A_i = θ̃^B_i; reason: the standard reading of the BB84 OT protocol of [BBCS91, DFL+09a]
--   - encoding: 'a family F of universal hash functions' applied to x|_{I_i} (length |I_i|) → HashFamily (keyed functions); IsUniversalHash H n ℓ: Carter-Wegman universal from n(k)-bit inputs to ℓ(k)-bit outputs; x|_I is padded with zeros to n(k) bits; reason: the hash input length is fixed as in [DFL+09a]; padding is injective on strings of one length
--   - reading: 'a family F of universal hash functions' used by the parties and the simulators → IsEfficientHash H: keys of polynomial length computable from 1^k, the functions evaluable in polynomial time; reason: a protocol family of hash functions is efficiently sampleable and computable; otherwise no simulator that runs the honest party's code is quantum-polynomial-time
--   - correction: parameters n, m, ℓ are arbitrary (functions of k) → PolyParam n ∧ PolyParam m ∧ PolyParam ℓ: each is computable from 1^k in polynomial time (so polynomially bounded); reason: added assumption: the simulators of Lemmas 22, 23, 25 run the honest parties' code, whose work per activation is linear in m(k) and needs m(k), n(k), ℓ(k); for super-polynomial or not efficiently computable parameters no quantum-polynomial-time simulator exists for a quantum-polynomial-time adversary. Excluded cases: n, m or ℓ super-polynomial or not polynomial-time computable (for m = ⌈n/(1−α)⌉, ℓ = ⌊λn⌋ this excludes α, λ for which these are not polynomial-time computable)
--   - reading: 'Let 0 < α < 1 and 0 < λ < 1/4 be constants. Assume m = ⌈n/(1 − α)⌉ and ℓ = ⌊λn⌋ and that n grows at least linearly in the security parameter' → real α ∈ (0,1), lam ∈ (0, 1/4); m k = ⌈n k/(1 − α)⌉₊, ℓ k = ⌊lam · n k⌋₊; ∃ c > 0, ∃ k₀, ∀ k ≥ k₀, c·k ≤ n k; reason: n, m, ℓ are functions of k; 'grows at least linearly' in its eventual form
--   - correction: Definition 21: π_QOT is π_QROT with Alice's input (v0, v1), t_i := s_i ⊕ v_i and Bob's output s ⊕ t_c (Step 10 'output (s0, s1)' not removed) → Alice of π_QOT has no output; she waits for her input before Step 10; reason: F_OT gives Alice no output, so with Alice outputting (s0, s1) the environment distinguishes; in the proof π_QOT is π'_QOT with F_ROT replaced by π_QROT, where Alice's (s0, s1) go to her own program
-- source:
--   arXiv:0910.2912v1, Theorem 27, p. 26

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program
import Definitions.hex_ad.hex_0d.Def_QuantumUC_Functionalities
import Definitions.hex_79.hex_f6.Def_QuantumUC_OTProtocol

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

open QAlgorithms.Complexity (PolyTimeComputable unary)

/-- arXiv:0910.2912v1, **Theorem 27**, p. 26: let `0 < α < 1` and `0 < λ < 1/4` be constants,
`m = ⌈n/(1 − α)⌉`, `ℓ = ⌊λn⌋`, `n` growing at least linearly in the security parameter. Then the
protocol `π_QOT` (Definition 21) statistically quantum-UC-emulates `F^{A→B,ℓ}_OT`. -/
theorem theorem_27 (α lam : ℝ) (hα : 0 < α ∧ α < 1) (hlam : 0 < lam ∧ lam < 1 / 4)
    (n m ℓ : ℕ → ℕ) (hm : ∀ k, m k = ⌈(n k : ℝ) / (1 - α)⌉₊) (hℓ : ∀ k, ℓ k = ⌊lam * (n k : ℝ)⌋₊)
    (hlin : ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, c * (k : ℝ) ≤ (n k : ℝ))
    (hpar : PolyParam n ∧ PolyParam m ∧ PolyParam ℓ)
    (H : HashFamily) (hH : IsUniversalHash H n ℓ) (hHe : IsEfficientHash H) :
    StatQuantumUCEmulatesF (piQOT n m ℓ H) (FOT ℓ) := by sorry

end QuantumUC
