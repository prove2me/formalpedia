-- Prove2me | Theorems.hex_7e.hex_2d.Thm_SmoothVDCP_lemma_4_2
-- name    : SmoothVDCP.lemma_4_2
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:45:43.400552+00:00
-- url     : https://prove2.me/theorems/7e2d2ce1-4a0e-5bf5-bd64-dd50b8a9e012
-- title:
--   Lemma 4.2 — Fourier sampling of a dihedral coset state
-- statement:
--   Let $G$ be a finite abelian group with dual group $\widehat G$ of complex characters, and let $s,x\in G$. Start from
--   $$\psi=\frac1{\sqrt2}\bigl(|0,x\rangle+|1,x+s\rangle\bigr)$$
--   and apply the Fourier transform $|y\rangle\mapsto|G|^{-1/2}\sum_{a\in\widehat G}a(y)\,|a\rangle$ to the second register, obtaining amplitudes $\Psi(b,a)$ for $b\in\{0,1\}$ and $a\in\widehat G$. Then for every $a\in\widehat G$:
--   1. measuring the second register gives $a$ with probability $\sum_{b}|\Psi(b,a)|^2=1/|\widehat G|$, so the label is uniform on $\widehat G$;
--   2. the residual qubit is, up to a global phase, the binary Fourier sample
--   $$\frac1{\sqrt2}\bigl(|0\rangle+\chi_s(a)|1\rangle\bigr),\qquad \chi_s(a)=a(s).$$
--
--   This converts each dihedral coset sample into a phase qubit with a known uniform label.
--
--   **Formalization Note** Item 2 is stated as: there is $\gamma\in\mathbb C$ with $|\gamma|=1$ such that $\Psi(b,a)=|\widehat G|^{-1/2}\,\gamma\,\phi_a(b)$ for both $b$, where $\phi_a$ is the displayed qubit. The quantum state is a vector of amplitudes indexed by $\{0,1\}\times G$ (before) and $\{0,1\}\times\widehat G$ (after).
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.1, Lemma 4.2 and its proof (Fourier transform convention)

import Mathlib

namespace SmoothVDCP

/-- **Lemma 4.2 (Fourier sampling)**, arXiv:2611.18857v1, §4.1. Let `G` be a finite abelian
group and `s, x ∈ G`. Apply the Fourier transform `|y⟩ ↦ |G|^{-1/2} ∑_{a ∈ Ĝ} a(y) |a⟩` to the
second register of `(|0, x⟩ + |1, x + s⟩)/√2`, giving amplitudes `Ψ(b, a)`. Measuring the label
`a ∈ Ĝ` yields every `a` with probability `1/|Ĝ|`, and the residual qubit is, up to a global
phase, `(|0⟩ + χ_s(a)|1⟩)/√2` with `χ_s(a) = a(s)`. -/
theorem lemma_4_2 (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (s x : G) :
    let ψ : Bool × G → ℂ := fun by' => (1 / Real.sqrt 2 : ℂ) *
      ((if by' = (false, x) then 1 else 0) + (if by' = (true, x + s) then 1 else 0))
    let Ψ : Bool × AddChar G ℂ → ℂ := fun ba =>
      ∑ y : G, ψ (ba.1, y) * ((1 / Real.sqrt (Fintype.card G) : ℂ) * ba.2 y)
    ∀ a : AddChar G ℂ,
      (∑ b : Bool, ‖Ψ (b, a)‖ ^ 2) = 1 / (Fintype.card (AddChar G ℂ) : ℝ) ∧
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ b : Bool,
        Ψ (b, a) = (1 / Real.sqrt (Fintype.card (AddChar G ℂ)) : ℂ) * γ *
          ((1 / Real.sqrt 2 : ℂ) * (if b then a s else 1)) := by sorry

end SmoothVDCP
