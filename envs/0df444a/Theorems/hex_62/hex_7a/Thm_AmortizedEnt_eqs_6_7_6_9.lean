-- Prove2me | Theorems.hex_62.hex_7a.Thm_AmortizedEnt_eqs_6_7_6_9
-- name    : AmortizedEnt.eqs_6_7_6_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:10.195852+00:00
-- url     : https://prove2.me/theorems/627ab416-b585-5f29-b461-0c4509161d76
-- title:
--   Eqs. (6.7)–(6.9) — upper bounds on $P^\leftrightarrow(\mathcal N_p)$ and $Q_{PPT,\leftrightarrow}(\mathcal N_p)$ via $\Phi(\overline{\mathcal N}_p)$
-- statement:
--   For every $p\in[0,1]$, with $\mathcal N_p=p\mathcal A_p+(1-p)\mathcal D_p$, $\overline{\mathcal N}_p(\rho)=\frac12[\mathcal N_p(\rho)+X\mathcal N_p(X\rho X)X]$ and $\Phi(\overline{\mathcal N}_p)$ the Choi state of $\overline{\mathcal N}_p$:
--   $$P^\leftrightarrow(\mathcal N_p)\le E_R(A;B)_{\Phi(\overline{\mathcal N}_p)}+p^2+g(p^2/2),\qquad Q_{PPT,\leftrightarrow}(\mathcal N_p)\le R(A;B)_{\Phi(\overline{\mathcal N}_p)}+p^2+g(p^2/2),$$
--   $$P^\leftrightarrow(\mathcal N_p),\ Q_{PPT,\leftrightarrow}(\mathcal N_p)\le E_{PPT}(A;B)_{\Phi(\overline{\mathcal N}_p)}+p^2+g(p^2/2),$$
--   $E_{PPT}$ the relative entropy to PPT states.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - encoding: the channels N_p and N̄_p of (6.1)–(6.6) → channels Np, Nb agreeing with the formulas (6.1)–(6.6) on every operator; reason: for p ∈ [0, 1] these formulas define channels; the hypotheses name them
--   - reading: an "(n, 2^{n(R−δ)}, ε) protocol" → an (n, K, ε) protocol with natural K ≥ 2^{n(R−δ)}; reason: 2^{n(R−δ)} is in general not an integer; this reading gives the largest capacity, so the upper bound keeps full strength
--   - reading: (n, K, ε) defined by criterion (3.11) for the purified protocol → criterion (3.13): F(ω_{K_AS_AK_BS_B}, γ) ≥ 1 − ε for a private state γ, shields arbitrary local outputs of the final LOCC channel; reason: the paper states (3.11) and (3.13) are fully equivalent; every purified protocol's shields are local outputs, so the class contains the paper's
--   - reading: "T_{B'} ∘ N_{AB→A'B'} ∘ T_B" in the definition of a PPT channel P (p. 18) → T_{B'} ∘ P ∘ T_B CPTP, with P itself a channel; reason: the sentence defines P; the letter N is a notation slip
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Eqs. (6.7)-(6.9) (Section 6), p. 22 (PDF p. 22)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_f0.hex_71.Def_AmortizedEnt_Protocols
import Definitions.hex_d1.hex_c7.Def_AmortizedEnt_QubitChannels

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Eqs. (6.7)–(6.9)** (arXiv:1707.07721v3, Section 6, p. 22). For `p ∈ [0, 1]`, the qubit
channel `N_p = pA_p + (1 − p)D_p` and `N̄_p(ρ) = ½[N_p(ρ) + XN_p(XρX)X]` with Choi state
`Φ(N̄_p)`:
`P^↔(N_p) ≤ E_R(A;B)_{Φ(N̄_p)} + p² + g(p²/2)` (6.7),
`Q_{PPT,↔}(N_p) ≤ R(A;B)_{Φ(N̄_p)} + p² + g(p²/2)` (6.8), and
`P^↔(N_p), Q_{PPT,↔}(N_p) ≤ E_PPT(A;B)_{Φ(N̄_p)} + p² + g(p²/2)` (6.9).
The channels are given as `Np`, `Nb` agreeing with the formulas on every operator. -/
theorem eqs_6_7_6_9 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Np Nb : WildeQIT.QChannel (Fin 2) (Fin 2)) (hNp : ∀ X, Np.apply X = npMap p X)
    (hNb : ∀ X, Nb.apply X = nbarMap p X) :
    skaCapacity Np ≤ relEntEnt.val (choiState Nb) + ((p ^ 2 + gFun (p ^ 2 / 2) : ℝ) : EReal) ∧
    pptCapacity Np ≤ rains.val (choiState Nb) + ((p ^ 2 + gFun (p ^ 2 / 2) : ℝ) : EReal) ∧
    skaCapacity Np ≤ relEntPPT.val (choiState Nb) + ((p ^ 2 + gFun (p ^ 2 / 2) : ℝ) : EReal) ∧
    pptCapacity Np ≤ relEntPPT.val (choiState Nb) + ((p ^ 2 + gFun (p ^ 2 / 2) : ℝ) : EReal) := by sorry

end AmortizedEnt
