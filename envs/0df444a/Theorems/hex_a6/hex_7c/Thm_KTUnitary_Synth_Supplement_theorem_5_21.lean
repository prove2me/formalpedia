-- Prove2me | Theorems.hex_a6.hex_7c.Thm_KTUnitary_Synth_Supplement_theorem_5_21
-- name    : KTUnitary.Synth.Supplement.theorem_5_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-16T08:18:04.196046+00:00
-- url     : https://prove2.me/theorems/a67c5f00-0a06-4cf2-a836-2fc0753440e7
-- title:
--   Theorem 5.21 — $\mathcal U\in\mathsf{projUnitaryK}$ iff $\mathcal U\otimes\mathcal U^*\in\mathsf{unitaryK}$
-- statement:
--   Let $\mathsf K\in\{\mathsf P,\mathsf{PSPACE}\}$. For every unitary language $\mathcal U=\{U_n\}_{n\in\mathbb N}$,
--   $$\mathcal U\in\mathsf{projUnitaryK}\iff \mathcal U\otimes\mathcal U^*\in\mathsf{unitaryK},$$
--   where $\mathcal U\otimes\mathcal U^*$ is the unitary language with member $U_n\otimes U_n^*$ on $2n$ qubits and $U_n^*$ is the entrywise complex conjugate of $U_n$.
--
--   Here $\mathsf{unitaryK}$ (Definition 5.2) asks for a uniform family of circuits on $n+a$ qubits, $a\le\mathrm{poly}(n,\log1/\varepsilon)$, whose operator-norm distance to some **extension** of $U_n$ (a unitary $\overline U$ with $\overline U|\psi\rangle|0^a\rangle=(U_n|\psi\rangle)|0^a\rangle$) is at most $\varepsilon$; $\mathsf{projUnitaryK}$ (Definition 5.12) asks the same with a **dilation** (a unitary with $\overline U|\psi\rangle|0^a\rangle=(U_n|\psi\rangle)|g\rangle$ for one garbage state $|g\rangle$). For $\mathsf K=\mathsf P$ the family is time-uniform, for $\mathsf K=\mathsf{PSPACE}$ space-uniform. Both values of $\mathsf K$ and both directions are stated.
--
--   Together with Theorem 5.20, it shows that the conjugate $U^*$ can replace the adjoint $U^\dagger$ in the characterization of the projective classes.
--
--   Differences from the source:
--   - encoding: every precision ε > 0 → ε = 2^{−l} for l ∈ ℕ, passed in unary as 1^l; reason: footnote 4, p. 14 assumes ε = 2^{−λ} without loss of generality
--   - reading: "an FPTEAS encoding f" of the gates → one encoding f per circuit family, fixed for all n and ε; reason: Definition 4.2 speaks of a single encoding; the family's machine must output finitely described gates
--   - encoding: a polynomial-space machine with a write-only output tape prints the circuit → the description has length ≤ 2^{poly}, every gate description has polynomial length, and its bits form a PSPACE language; reason: equivalent: count output bits to answer a bit query, or print bit after bit
--   - encoding: Turing machines and quantum circuits with FPTEAS-encoded gates → the published OTM model and the circuit structure UCircuit with explicit descriptions over Bits n; reason: an explicit model of the conventions of §4; same classes
--   - encoding: the unrelativized classes unitaryK and projUnitaryK → the classes relative to the empty language ∅ = fun _ => false: unitaryK(emb ∅) and projUnitaryK(∅); reason: emb ∅ is the identity on every number of qubits (proved in the verification file), so its oracle gates are identities and the classes are the oracle-free ones of Definitions 5.2 and 5.12
--   - encoding: an a-qubit garbage state |g⟩ → any vector g on the a ancilla qubits; reason: for unitary Ū and unitary U_n, Ū|ψ⟩|0^a⟩ = (U_n|ψ⟩)|g⟩ forces ‖g‖ = 1; same instances
--   - encoding: 𝒰 ⊗ 𝒰* = {U_n ⊗ U_n*}_{n∈ℕ} → the unitary language with member U_n ⊗ U_n* on 2n qubits (U_n on the first n wires, U_n* the entrywise conjugate) and the identity on an odd number of qubits; reason: a unitary language has a member on every number of qubits; identities are in every class, and poly(2n, log 1/ε) = poly(n, log 1/ε)
-- source:
--   Kretschmer, Tang, Unitary Complexity in Polynomial Space, arXiv:2610.03705 (revision of 2026-10-31), Theorem 5.21, p. 22

import Mathlib
import Definitions.hex_2d.hex_d0.Def_KTUnitary_Synth_emb
import Definitions.hex_f9.hex_ed.Def_KTUnitary_Synth_unitaryP
import Definitions.hex_ca.hex_ec.Def_KTUnitary_Synth_unitaryPSPACE
import Definitions.hex_67.hex_d5.Def_PSPACEOracleSynth_Main_Dilation
import Definitions.hex_da.hex_67.Def_KTUnitary_Synth_Supplement_tensorConj

open QAlgorithms.Complexity QAdvFew.PoQOracle PSPACEOracleSynth.Main

namespace KTUnitary.Synth.Supplement

/-- **Theorem 5.21** (Kretschmer, Tang, *Unitary Complexity in Polynomial Space*, arXiv:2610.03705 (revision of 2026-10-31), Theorem 5.21, p. 22).
"Let `K ∈ {P, PSPACE}`. Then `𝒰 ∈ projUnitaryK` if and only if `𝒰 ⊗ 𝒰* ∈ unitaryK`."

Here `𝒰 ⊗ 𝒰*` is `tensorConj 𝒰` (member `U_n ⊗ U_n^*` on `2n` qubits with `U_n^*` the entrywise
complex conjugate, the identity on an odd number of qubits).

**Formalization Note** The unrelativized classes are the classes relative to the empty language
`∅ = fun _ => false`: `unitaryK = unitaryK^{emb ∅}` (published `KTUnitary.Synth.unitaryP`/`unitaryPSPACE`)
and `projUnitaryK = projUnitaryK^∅` (published `PSPACEOracleSynth.Main.projUnitaryP`/`projUnitaryPSPACE`).
`emb ∅` is the identity on every number of qubits, so every oracle gate is an identity and these
are the oracle-free classes of Definitions 5.2 and 5.12. `ε = 2^{−l}` (footnote 4, p. 14). Both
`K = P` and `K = PSPACE` are stated, as a conjunction. -/
theorem theorem_5_21 :
    (∀ U : ULang, U ∈ projUnitaryP (fun _ : Str => false) ↔
      tensorConj U ∈ unitaryP (emb (fun _ : Str => false))) ∧
    (∀ U : ULang, U ∈ projUnitaryPSPACE (fun _ : Str => false) ↔
      tensorConj U ∈ unitaryPSPACE (emb (fun _ : Str => false))) := by sorry

end KTUnitary.Synth.Supplement
