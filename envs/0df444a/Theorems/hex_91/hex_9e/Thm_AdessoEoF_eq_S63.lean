-- Prove2me | Theorems.hex_91.hex_9e.Thm_AdessoEoF_eq_S63
-- name    : AdessoEoF.eq_S63
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:16.995484+00:00
-- url     : https://prove2.me/theorems/919ead8b-1995-5f87-a784-dfdbac61af1d
-- title:
--   Eq. (S63) — fixed-entanglement extremality: $E(\psi)\le\mathcal E(q)\Rightarrow\langle\hat D_t\rangle_\psi\ge d_t(q)$
-- statement:
--   For every normalized finite-energy pure two-mode state $|\psi\rangle$, every $0<t\le1$ and every $0\le q\le t$ with $q<1$:
--
--   $$
--   E(\psi)\le\mathcal E(q)\quad\Longrightarrow\quad\langle\hat D_t\rangle_\psi\ge d_t(q).
--   $$
--
--   At fixed entanglement the two-mode squeezed vacuum has the smallest generalized EPR expectation (the extremality conjecture of Ivan and Simon).
--
--   Differences from the source:
--   - encoding: states and operators on the Fock space → coefficient functions and Fock-basis matrices; one mode has index type `Unit → ℕ` ($\cong\mathbb N$); reason: a separable Hilbert space with its Fock basis; same instances
--   - encoding: $E(\psi)=S(\rho_A)=-\sum_k c_k^2\ln c_k^2$ → von Neumann entropy (nats) of $\mathrm{Tr}_B|\psi\rangle\langle\psi|$ from a spectral decomposition, valued in $[0,\infty]$; reason: the eigenvalues of $\rho_A$ are the squared Schmidt coefficients; same value
--   - reading: $q\le t$ → $0\le q\le t$, $q<1$, $0<t\le1$; reason: $q$ is the TMSV parameter of Eq. (5) ($0\le q<1$); the boundary cases $q=0$ and $q=t<1$ are included
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 10, Eq. (S63)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ENNReal

namespace AdessoEoF

/-- **Fixed-entanglement extremality, Eq. (S63).** arXiv:2608.01909v3, p. 10. For every normalized
finite-energy pure two-mode state `ψ`, every `0 < t ≤ 1` and every `0 ≤ q ≤ t` with `q < 1`:
if `E(ψ) ≤ ℰ(q)` then `⟨D̂_t⟩_ψ ≥ d_t(q)`. -/
theorem eq_S63 (ψ : TwoModeIdx → ℂ) (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (q t : ℝ)
    (hq0 : 0 ≤ q) (hqt : q ≤ t) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hent : entEntropy ψ ≤ ENNReal.ofReal (calE q)) :
    ENNReal.ofReal (dt t q) ≤ eprExp false t () () ψ := by sorry

end AdessoEoF
