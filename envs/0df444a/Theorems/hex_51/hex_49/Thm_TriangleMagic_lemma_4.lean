-- Prove2me | Theorems.hex_51.hex_49.Thm_TriangleMagic_lemma_4
-- name    : TriangleMagic.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:11.72931+00:00
-- url     : https://prove2.me/theorems/51498cb7-3d29-5179-ab67-933035451ec4
-- title:
--   Lemma 4: every $n$-qubit pure state has fidelity at least $3/(d+2)$ with some stabilizer pure state
-- statement:
--   **Lemma 4.** Let $n\ge1$ and $d=2^n$. The value $\alpha=\min_\psi\big[\max_{\rho\in\mathrm{Stab}}\langle\psi|\rho|\psi\rangle\big]$ is at least $\frac3{d+2}$: for every $n$-qubit pure state $\psi$ there is a pure stabilizer state $\phi$ with $|\langle\psi|\phi\rangle|^2=\mathrm{Tr}(\psi\phi)\ge\frac3{d+2}$.
--
--   Differences from the source:
--   - reading: $\min_\psi$ (in the text, over magic $\psi$) → every unit vector $\psi$; reason: the lemma writes $\min_\psi$ over pure states; stabilizer $\psi$ have value $1$, so the bound over all $\psi$ is the bound over magic $\psi$
--   - encoding: $\min_\psi\max_{\rho\in\mathrm{Stab}}\langle\psi|\rho|\psi\rangle\ge3/(d+2)$ → for every $\psi$ some pure stabilizer $\phi$ has $\mathrm{Re\,Tr}(\psi\phi)\ge3/(2^n+2)$; reason: $\langle\psi|\rho|\psi\rangle$ is linear in $\rho$, so its maximum over $\mathrm{Stab}$ is attained at one of the finitely many pure stabilizer states
--   - reading: "$d$ is the dimension of $\psi$" → $d=2^n$, $n\ge1$; reason: stabilizer states are $n$-qubit states
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Lemma 4, p. 15

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Lemma 4** (arXiv:2512.16777v2, p. 15). `α = min_ψ max_{ρ ∈ Stab} ⟨ψ|ρ|ψ⟩ ≥ 3/(d + 2)`: every
`n`-qubit pure state `ψ` (`d = 2ⁿ`) has fidelity at least `3/(d + 2)` with some stabilizer pure
state. -/
theorem lemma_4 (n : ℕ) (hn : 1 ≤ n) (ψ : Ket n) (hψ : IsUnitKet ψ) :
    ∃ φ : Ket n, IsStabilizerState φ ∧ 3 / ((2 : ℝ) ^ n + 2) ≤ ovl (proj ψ) (proj φ) := by sorry

end TriangleMagic
