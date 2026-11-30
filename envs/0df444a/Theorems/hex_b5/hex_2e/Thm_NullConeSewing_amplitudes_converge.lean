-- Prove2me | Theorems.hex_b5.hex_2e.Thm_NullConeSewing_amplitudes_converge
-- name    : NullConeSewing.amplitudes_converge
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:23:25.891128+00:00
-- url     : https://prove2.me/theorems/b52e4787-1485-4405-9656-0bba655fecef
-- title:
--   Sewing amplitude convergence through finitely many contractive cuts
-- statement:
--   Let $U_j$ be complex-linear isometries on a complex inner-product space and let $P_{a,j}$ be linear contractions depending on a filter parameter $a$. Start both chains at $\psi$ and define $u_{j+1}=U_j u_j$ and $v_{a,j+1}=P_{a,j}U_j v_{a,j}$. Fix $n$ and assume $P_{a,j}u_{j+1}\to u_{j+1}$ for every $j<n$. For each last isometry $W$ and each test $\phi$,
--
--   $$
--   \langle\phi,Wv_{a,n}\rangle\longrightarrow\langle\phi,Wu_n\rangle.
--   $$
--
--   The same parameter and filter can govern the entire finite chain of cuts.
-- source:
--   Original Prove2Me finite sewing result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (4.31), https://arxiv.org/html/2611.34924v1#S4.E31.

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Group.Continuity
open Filter
open scoped Topology

theorem NullConeSewing.amplitudes_converge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]  {α : Type*} {F : Filter α} (U : ℕ → E ≃ₗᵢ[ℂ] E)
    (P : α → ℕ → E →L[ℂ] E) (hP : ∀ a j z, ‖P a j z‖ ≤ ‖z‖)
    (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ)
    (restore :
      let u : ℕ → E := Nat.rec ψ (fun j v => U j v)
       ∀ j < n, Tendsto (fun a => P a j (u (j+1))) F (𝓝 (u (j+1)))) :
    let u : E := Nat.rec ψ (fun j v => U j v) n
    let c : α → E := fun a => Nat.rec ψ (fun j v => P a j (U j v)) n
    Tendsto (fun a => inner ℂ φ (last (c a))) F (𝓝 (inner ℂ φ (last u))) := by sorry
