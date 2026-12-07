-- Prove2me | Theorems.hex_4f.hex_17.Thm_HaagDuality2D_lemma_A_0_2
-- name    : HaagDuality2D.lemma_A_0_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:15.958715+00:00
-- url     : https://prove2.me/theorems/4f17e798-ccce-5809-9719-c99724d697ff
-- title:
--   Lemma A.0.2 — every cone is a cone-like region up to finitely many sites (corrected: Eq. (105))
-- statement:
--   For every cone $\Lambda=\Lambda_{a,\theta,\varphi}\subset\mathbb R^2$ and every $\varepsilon>0$ there is a cone-like region $\Gamma_{\varepsilon,\Lambda}\subset\mathbb R^2$ (Definition 4.1.1) such that
--   $$\Lambda\cap\Gamma_{\varepsilon,\Lambda}^c\cap\mathbb Z^2\quad\text{and}\quad\Gamma_{\varepsilon,\Lambda}\cap\Lambda_\varepsilon^c\cap\mathbb Z^2$$
--   are finite, where $\Lambda_\varepsilon=\Lambda_{a,\theta,\varphi+\varepsilon}$.
--
--   It lets Haag duality for cone-like regions be transported to cones.
--
--   Differences from the source:
--   - correction: Eq. (105): $C_{\kappa'}\subseteq\Gamma\subseteq C_{\kappa'}$ → $C_\kappa\subseteq\Gamma\subseteq C_{\kappa'}$ for some cones $C_\kappa,C_{\kappa'}$; reason: as printed $\Gamma$ would equal a cone, which is never the region between two staircase paths, so no cone-like region would exist; the figure on p. 39 (inner angle $\kappa$, outer angle $\kappa'$) and Lemma A.0.2 use an inner and an outer cone
--   - reading: Definition 4.1.1: $L_1\cap L_2=\emptyset$ → $L_1\cap L_2=\{a\}$; reason: both paths start at $a$, so the intersection always contains $a$
--   - encoding: the open region between $L_1$ and $L_2$, taken counterclockwise from $L_1$ to $L_2$ → the connected component of $\mathbb R^2\setminus(L_1\cup L_2)$ containing the point at distance $\sqrt2/4$ from $a$, $45^\circ$ counterclockwise from the first step of $L_1$; reason: near $a$ only the first segments of the paths are present, so this point lies in the sector swept counterclockwise from $L_1$ to $L_2$
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 60, Lemma A.0.2

import Mathlib
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice

namespace HaagDuality2D

/-- Lemma A.0.2: for every cone `Λ = Λ_{a,θ,φ}` and every `ε > 0` there is a cone-like region
`Γ` with `Λ ∩ Γᶜ ∩ ℤ²` and `Γ ∩ Λ_εᶜ ∩ ℤ²` finite, where `Λ_ε = Λ_{a,θ,φ+ε}`. -/
theorem lemma_A_0_2 (a : ℝ × ℝ) (θ φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi) (ε : ℝ) (hε : 0 < ε) :
    ∃ Γ : Set (ℝ × ℝ), IsConeLikeRegion Γ ∧
      (latticePts (cone a θ φ) ∩ (latticePts Γ)ᶜ).Finite ∧
      (latticePts Γ ∩ (latticePts (cone a θ (φ + ε)))ᶜ).Finite := by sorry

end HaagDuality2D
