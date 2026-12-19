-- Prove2me | Theorems.hex_5e.hex_f7.Thm_ProperEqExtensive_Sec21_nf_properEq_iff
-- name    : ProperEqExtensive.Sec21.nf_properEq_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:54:30.195617+00:00
-- url     : https://prove2.me/theorems/5ef7e111-8762-5b60-b621-5641b3bfbf5d
-- title:
--   Normal-form games as EFGs: polytope-game proper equilibria $=$ proper equilibria
-- statement:
--   For normal-form games viewed as extensive-form games, normal-form proper equilibria in the sense of polytope games coincide with classical proper equilibria.
--
--   Let $G$ be a finite normal-form game with $n$ players, in which player $i$ has the pure strategies $\{0,\dots,a_i\}$ and rational utilities $u_i(s)$. Let $\Gamma_G$ be the same game as an extensive-form game, in which every player makes one choice. Its sequence-form polytope for player $i$ is $X_i=\{(1,\pi_i):\pi_i\in\Delta_{a_i+1}\}$, with vertices $e_\varnothing+e_{b^+}$. Then for every profile $\pi=(\pi_i)_i$ of vectors $\pi_i\in\mathbb R^{a_i+1}$,
--   $$\pi\ \text{is a proper equilibrium of }G\iff\bigl((1,\pi_i)\bigr)_i\ \text{is a normal-form proper equilibrium of }\Gamma_G .$$
--
--   The right side is the notion of Section 2.1: a point $x\in\prod_iX_i$ is a proper equilibrium of the polytope game if $x=\mathbb E_{s\sim\lambda}[s]$ for a proper equilibrium $\lambda$ of the normal-form game whose pure strategies are the vertices of the $X_i$. The theorem checks that this convention, applied to a normal-form game presented as an extensive-form game, recovers Definition 2.5.
--
--   **Formalization Note** $G$ is `nfGame n a u` and $\Gamma_G$ is `nfEFG n a u` (platform definition `ProperEqExtensive_NFEmbed`). The left side is `NFGame.IsProperEq` and the right side is `EFG.IsNFProperEqPoint`; $(1,\pi_i)$ is `Fin.cons 1 (π i)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1 (polytope games as concise normal-form games; equilibria of points x = E_{s~λ} s), p. 5 (PDF p. 7), and Definition 2.5.

import Mathlib
import Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem nf_properEq_iff (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)
    (π : ∀ i, Fin (a i + 1) → ℝ) :
    (nfGame n a u).IsProperEq π ↔
      (nfEFG n a u).IsNFProperEqPoint (fun j => (Fin.cons (1 : ℝ) (π j) : Fin (a j + 2) → ℝ)) := by
  sorry

end ProperEqExtensive.Sec21
