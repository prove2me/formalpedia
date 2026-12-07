-- Prove2me | Theorems.hex_cd.hex_b4.Thm_HaagDuality2D_lemma_2_1_4
-- name    : HaagDuality2D.lemma_2_1_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:02.543086+00:00
-- url     : https://prove2.me/theorems/cdb4ffe9-5200-5fb4-b674-1a75b05174ec
-- title:
--   Lemma 2.1.4 — two density conditions on zero-energy subspaces imply $\pi(\mathcal A_{\Gamma^c})'=\pi(\mathcal A_\Gamma)''$
-- statement:
--   Assume Setting 2.1.2 and let $\Gamma\subset\mathbb Z^2$, with $P_\Gamma$, $P_{\Gamma^c}$ as in Lemma 2.1.3 and $M_h$ the self-adjoint part of $M$. Suppose that
--   $$\overline{\big(P_\Gamma P_{\Gamma^c}\pi(\mathcal A_\Gamma)''_hP_{\Gamma^c}P_\Gamma+iP_\Gamma P_{\Gamma^c}\pi(\mathcal A_{\Gamma^c})''_hP_\Gamma P_{\Gamma^c}\big)\Omega}=P_\Gamma P_{\Gamma^c}\mathcal H\qquad(11)$$
--   and
--   $$P_{\Gamma^c}\mathcal H=\overline{\pi(\mathcal A_\Gamma)\Omega}.\qquad(12)$$
--   Then
--   $$\pi(\mathcal A_{\Gamma^c})'=\pi(\mathcal A_\Gamma)''.\qquad(13)$$
--
--   This reduces Haag duality to the efficient entanglement of the zero-energy subspaces inside and outside $\Gamma$.
--
--   Differences from the source:
--   - encoding: $(M_h+iN_h)\Omega$ and $\overline{\pi(\mathcal A_\Gamma)\Omega}$ → the set of vectors $(a'+ib')\Omega$ with $a'$, $b'$ the displayed compressions of self-adjoint $a\in\pi(\mathcal A_\Gamma)''$, $b\in\pi(\mathcal A_{\Gamma^c})''$, and the closure of $\{\pi(X)\Omega: X\text{ local in }\Gamma\}$; reason: $\pi(\mathcal A_\Gamma)\Omega$ and $\pi(\mathcal A_{\Gamma,\mathrm{loc}})\Omega$ have the same closure
--   - encoding: the quasi-local C*-algebra $\mathcal A_\Gamma$ (norm closure of local algebras), its states and representations → compatible families of local states and of unital $*$-representations of the local algebras; $\pi(\mathcal A_\Gamma)''$ is the bicommutant of $\bigcup_{S\subset\Gamma\text{ finite}}\pi(\mathcal A_S)$; reason: equivalent: states and representations restrict to and extend uniquely from the local algebras, and a bicommutant is unchanged by norm closure
--   - generalization: site dimension $d\ge 2$ → any non-empty finite basis $\iota$ of the site space ($d\ge1$); reason: specializes to $d\ge2$
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 6, Lemma 2.1.4

import Mathlib
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal

open scoped ComplexOrder Matrix InnerProductSpace Topology
open Filter

namespace HaagDuality2D

/-- Lemma 2.1.4: in Setting 2.1.2, let `Γ ⊂ ℤ²`. If
`closure((P_Γ P_{Γᶜ} π(A_Γ)''_h P_{Γᶜ} P_Γ + i P_Γ P_{Γᶜ} π(A_{Γᶜ})''_h P_Γ P_{Γᶜ}) Ω) = P_Γ P_{Γᶜ} ℋ`
(Eq. (11)) and `P_{Γᶜ} ℋ = closure(π(A_Γ) Ω)` (Eq. (12)), then `π(A_{Γᶜ})' = π(A_Γ)''` (Eq. (13)). -/
theorem lemma_2_1_4 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (ω₀ : QLState ι) (π : QLRep ι ℋ) (Ω : ℋ) (Φ : Interaction ι)
    (hset : Setting212 ω₀ π Ω Φ) (Γ : Set Site)
    (h11 : closure {v : ℋ | ∃ a ∈ vN π Γ, IsSelfAdjoint a ∧ ∃ b ∈ vN π Γᶜ, IsSelfAdjoint b ∧
        v = (projP π Φ Γ * projP π Φ Γᶜ * a * projP π Φ Γᶜ * projP π Φ Γ +
          Complex.I • (projP π Φ Γ * projP π Φ Γᶜ * b * projP π Φ Γ * projP π Φ Γᶜ)) Ω} =
      Set.range (projP π Φ Γ * projP π Φ Γᶜ))
    (h12 : Set.range (projP π Φ Γᶜ) =
      closure {v : ℋ | ∃ T ∈ localImage π Γ, v = T Ω}) :
    commutant π Γᶜ = vN π Γ := by sorry

end HaagDuality2D
