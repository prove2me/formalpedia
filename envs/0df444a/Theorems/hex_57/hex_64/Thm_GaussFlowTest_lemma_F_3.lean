-- Prove2me | Theorems.hex_57.hex_64.Thm_GaussFlowTest_lemma_F_3
-- name    : GaussFlowTest.lemma_F_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:35:16.39459+00:00
-- url     : https://prove2.me/theorems/5764c336-c437-58af-a3b5-e77ece118e48
-- title:
--   Lemma F.3 — the vacuum overlap $(I_A\otimes\langle\Omega|_B)g$ of a pure Gaussian is nonzero and Gaussian after normalization
-- statement:
--   Let $g$ be a pure Gaussian state on the modes $A\sqcup B$. Then $h=(I_A\otimes\langle\Omega|_B)g$ has Bargmann function $h(z_A)=g(z_A,0)$, $h\ne0$, and $h/\|h\|$ is pure Gaussian; if $g$ is centered (resp. coherent), so is $h/\|h\|$.
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: disjoint mode sets $A\sqcup B$ → $A$ the first $a$ and $B$ the last $b$ of $a+b$ modes (`Fin.append`); reason: relabelling modes is a passive Gaussian unitary preserving all three families
-- source:
--   arXiv:2609.40270v1, Lemma F.3, p. 68

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.3** (vacuum projection), arXiv:2609.40270v1, p. 68.
For a pure Gaussian `g` on the modes `A ⊔ B` (`A` the first `a` modes, `B` the last `b`), the vacuum
overlap on `B`, `h = (I_A ⊗ ⟨Ω|_B) g`, has Bargmann function `h(z_A) = g(z_A, 0)`, is nonzero, and
`h/‖h‖` is pure Gaussian; it is centered (resp. coherent) when `g` is. -/
theorem lemma_F_3 (a b : ℕ) (g : Ell2 (Fin (a + b) → ℕ)) (hg : g ∈ Gb (a + b)) :
    ∃ h : Ell2 (Fin a → ℕ), (∀ x, h x = g (Fin.append x 0)) ∧ h ≠ 0 ∧
      (∀ z : Fin a → ℂ, bargmann h z = bargmann g (Fin.append z 0)) ∧
      (((‖h‖⁻¹ : ℝ) : ℂ) • h) ∈ Gb a ∧
      (g ∈ Gb0 (a + b) → (((‖h‖⁻¹ : ℝ) : ℂ) • h) ∈ Gb0 a) ∧
      (g ∈ Coh (a + b) → (((‖h‖⁻¹ : ℝ) : ℂ) • h) ∈ Coh a) := by sorry

end GaussFlowTest
