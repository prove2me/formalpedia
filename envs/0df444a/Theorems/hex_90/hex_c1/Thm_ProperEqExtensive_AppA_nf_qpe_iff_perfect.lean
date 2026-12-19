-- Prove2me | Theorems.hex_90.hex_c1.Thm_ProperEqExtensive_AppA_nf_qpe_iff_perfect
-- name    : ProperEqExtensive.AppA.nf_qpe_iff_perfect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:48:57.352411+00:00
-- url     : https://prove2.me/theorems/90c11ba0-261e-5c90-a413-9039bedcf99f
-- title:
--   In normal-form games, QPE $=$ perfect equilibrium
-- statement:
--   In normal-form games, quasi-perfect equilibria coincide with (normal-form) perfect equilibria.
--
--   Let $G$ be a finite normal-form game with $n$ players, in which player $i$ has the pure strategies $\{0,\dots,a_i\}$ and rational utilities $u_i(s)$. Let $\Gamma_G$ be $G$ viewed as an extensive-form game, in which each player makes a single choice and the sequence-form strategy of player $i$ is $(1,\pi_i)$ for a mixed strategy $\pi_i$. Then for every profile $\pi=(\pi_i)_i$ of vectors $\pi_i\in\mathbb R^{a_i+1}$,
--   $$\pi\ \text{is a perfect equilibrium of }G\iff\bigl((1,\pi_i)\bigr)_i\ \text{is a quasi-perfect equilibrium of }\Gamma_G .$$
--
--   Appendix A of the source uses this fact to show that the inclusion of normal-form proper equilibria in quasi-perfect equilibria can be strict: it suffices to take a normal-form game with a perfect equilibrium that is not proper.
--
--   **Formalization Note** $G$ is `nfGame n a u` and $\Gamma_G$ is `nfEFG n a u`, from the platform definition `ProperEqExtensive_NFEmbed`. Perfect equilibria are `NFGame.IsPerfectEq` (Definition 2.5), and quasi-perfect equilibria are `EFG.IsQuasiPerfectEq` (`ProperEqExtensive_QPE`). The vector $(1,\pi_i)$ is `Fin.cons 1 (π i)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix A, first paragraph ('in normal-form games, QPEs are equivalent to normal-form perfect equilibria'), p. 19 (PDF p. 21).

import Mathlib
import Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

namespace ProperEqExtensive.AppA

open ProperEqExtensive

theorem nf_qpe_iff_perfect (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)
    (π : ∀ i, Fin (a i + 1) → ℝ) :
    (nfGame n a u).IsPerfectEq π ↔
      (nfEFG n a u).IsQuasiPerfectEq (fun j => (Fin.cons (1 : ℝ) (π j) : Fin (a j + 2) → ℝ)) := by
  sorry

end ProperEqExtensive.AppA
