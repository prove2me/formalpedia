-- Prove2me | Theorems.hex_7b.hex_2e.Thm_QACTC0_corollary_9
-- name    : QACTC0.corollary_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:22:43.912339+00:00
-- url     : https://prove2.me/theorems/7b2e6a39-f839-5eb6-970a-1d1398b43a53
-- title:
--   Corollary 9 — exact nekomata in $\mathsf{QTC}^0$; $\mathsf{BQTC}^0=\mathsf{BQNC}^0_{\mathrm{wf}}$ and $\mathsf{EQTC}^0=\mathsf{EQNC}^0_{\mathrm{wf}}$
-- statement:
--   **Corollary 9.** (i) There are a depth $D$ and a constant $K$ such that for every $n\ge1$ some QTC circuit (one- and two-qubit unitaries and quantum threshold gates $U_{\mathrm{Th}_{\ge k}}$) of depth at most $D$ and size at most $K(n+1)^K$ exactly prepares an $n$-qubit nekomata from $|0\cdots0\rangle$. (ii) As a consequence, $\mathsf{BQTC}^0=\mathsf{BQNC}^0_{\mathrm{wf}}$ and (iii) $\mathsf{EQTC}^0=\mathsf{EQNC}^0_{\mathrm{wf}}$, as classes of languages.
--
--   Differences from the source:
--   - encoding: QTC and $\mathrm{QNC}_{\mathrm{wf}}$ circuits and their classes (p. 10) → the published `DepthOptQC.Synth.LayeredCircuit` over the gate sets `qtcGates`, `qncwfGates`; size = gates + qubits; classes with error $\le1/3$ or $0$, $|0\rangle$ ancillas, inputs at any placement, one output qubit; reason: the paper's definitions; qubit order immaterial
--   - encoding: exactly prepares a nekomata → `PreparesNekomata`: squared overlap $1$ with a unit nekomata on targets `tgt`; reason: equality up to a global phase, which $\eta_0,\eta_1$ absorb
--   - encoding: $n$ unrestricted → $n\ge1$; reason: a nekomata has $n\ge1$ target qubits
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Corollary 9, p. 11

import Mathlib
import Definitions.hex_6b.hex_fb.Def_QACTC0_LayeredCircuit

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Corollary 9** (arXiv:2601.03243v1, p. 11). There is a constant-depth polynomial-size QTC
circuit which exactly prepares a nekomata. As a consequence, `BQTC⁰ = BQNC⁰_wf` and
`EQTC⁰ = EQNC⁰_wf`. All three clauses are stated. -/
theorem corollary_9 :
    (∃ D K : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ (q : ℕ) (C : DepthOptQC.Synth.LayeredCircuit qtcGates q) (tgt : Fin n ↪ Fin q),
        C.depth ≤ D ∧ C.size + q ≤ K * (n + 1) ^ K ∧ PreparesNekomata C.unitary tgt) ∧
    {L : (n : ℕ) → (Fin n → Bool) → Bool | InBQTC0 L} = {L | InBQNC0wf L} ∧
    {L : (n : ℕ) → (Fin n → Bool) → Bool | InEQTC0 L} = {L | InEQNC0wf L} := by sorry

end QACTC0
