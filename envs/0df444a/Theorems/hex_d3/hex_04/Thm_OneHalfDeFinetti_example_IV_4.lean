-- Prove2me | Theorems.hex_d3.hex_04.Thm_OneHalfDeFinetti_example_IV_4
-- name    : OneHalfDeFinetti.example_IV_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:51.941343+00:00
-- url     : https://prove2.me/theorems/d304ea5e-4cdc-5a3e-99d4-f54df2c77757
-- title:
--   Example IV.4: for $d=k=3$, $f_3(r)$ in Werner coordinates and $T_3(\mathcal P^3)=\operatorname{conv}\{f_3(x_1),f_3(x_2),f_3(x_3)\}$
-- statement:
--   Let $d=k=3$, $\rho_\lambda=\rho^3_\lambda$, $S_1=\sum r_i^3$, $S_{21}=\sum_{i\ne j}r_i^2r_j$, $P=r_1r_2r_3$.
--
--   (a) $s_{(3)}=S_1+S_{21}+P$, $s_{(2,1)}=S_{21}+2P$, $s_{(1^3)}=P$, and for $r\in\mathrm{Spec}_3$ (Eq. (28)) $f_3(r)=(S_1+S_{21}+P)\rho_{(3)}+(2S_{21}+4P)\rho_{(2,1)}+P\rho_{(1^3)}$.
--
--   (b) $f_3(x_1)=\rho_{(3)}$, $f_3(x_2)=\tfrac12\rho_{(3)}+\tfrac12\rho_{(2,1)}$, $f_3(x_3)=\tfrac{10}{27}\rho_{(3)}+\tfrac{16}{27}\rho_{(2,1)}+\tfrac1{27}\rho_{(1^3)}$.
--
--   (c) For $r\in\mathrm{Spec}_3$ the coefficients $c_1=S_1-S_{21}+3P$, $c_2=4S_{21}-24P$, $c_3=27P$ are non-negative, sum to $1$, and $f_3(r)=c_1f_3(x_1)+c_2f_3(x_2)+c_3f_3(x_3)$.
--
--   (d) $T_3(\mathcal P^3)=\operatorname{conv}\{f_3(x_1),f_3(x_2),f_3(x_3)\}$ (a polytope).
--
--   Differences from the source:
--   - reading: "the polynomial coefficients are positive" → non-negative; reason: they vanish on the boundary of Δ(3) (c_3 = 0 at x_1; c_2 = 0 at x_1 and x_3)
--   - encoding: Werner states as vectors v = (v_(3), v_(2,1), v_(1³)) ∈ ℝ³ → operator identities in the basis ρ_(3), ρ_(2,1), ρ_(1³); reason: the identification ρ = Σ v_λ ρ_λ ↦ v is a linear isomorphism onto its image; same statements
--   - encoding: Spec_d, the d-dimensional spectra → all probability vectors r ∈ ℝ^d in any order; reason: f_k(r) is invariant under permuting r (p. 11); same set of states
--   - encoding: P^k(C^d) defined with probability measures → convex hull of the generating set (tensorPowMix); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Example IV.4, p. 11

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young
import Definitions.hex_af.hex_53.Def_OneHalfDeFinetti_Werner

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Example IV.4** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 11), `d = k = 3`, `ρ_λ = ρ^3_λ`, `S₁ = ∑ r_i³`, `S₂₁ = ∑_{i≠j} r_i² r_j`, `P = r₁r₂r₃`:
(a) `s_{(3)} = S₁ + S₂₁ + P`, `s_{(2,1)} = S₂₁ + 2P`, `s_{(1³)} = P` and, on `Spec_3`, Eq. (28):
`f_3(r) = (S₁ + S₂₁ + P) ρ_{(3)} + (2S₂₁ + 4P) ρ_{(2,1)} + P ρ_{(1³)}`;
(b) `f_3(x₁) = ρ_{(3)}`, `f_3(x₂) = ½ρ_{(3)} + ½ρ_{(2,1)}`, `f_3(x₃) = (10/27)ρ_{(3)} + (16/27)ρ_{(2,1)} + (1/27)ρ_{(1³)}`;
(c) on `Spec_3` the weights `c₁ = S₁ − S₂₁ + 3P`, `c₂ = 4S₂₁ − 24P`, `c₃ = 27P` are non-negative, sum to `1`, and
`f_3(r) = c₁ f_3(x₁) + c₂ f_3(x₂) + c₃ f_3(x₃)`; (d) `T_3(P³) = conv{f_3(x₁), f_3(x₂), f_3(x₃)}`. -/
theorem example_IV_4 :
    let ρ3 := wernerExtreme 3 3 ![3, 0, 0]
    let ρ21 := wernerExtreme 3 3 ![2, 1, 0]
    let ρ111 := wernerExtreme 3 3 ![1, 1, 1]
    let S1 : (Fin 3 → ℝ) → ℝ := fun r => ∑ i, r i ^ 3
    let S21 : (Fin 3 → ℝ) → ℝ := fun r => ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), r i ^ 2 * r j
    let P : (Fin 3 → ℝ) → ℝ := fun r => r 0 * r 1 * r 2
    let f : (Fin 3 → ℝ) → Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ := twirledProduct 3 3
    ((∀ r : Fin 3 → ℝ, schur 3 ![3, 0, 0] r = S1 r + S21 r + P r ∧ schur 3 ![2, 1, 0] r = S21 r + 2 * P r ∧
        schur 3 ![1, 1, 1] r = P r) ∧
      ∀ r ∈ Spec 3, f r = ((S1 r + S21 r + P r : ℝ) : ℂ) • ρ3 + ((2 * S21 r + 4 * P r : ℝ) : ℂ) • ρ21 +
        ((P r : ℝ) : ℂ) • ρ111) ∧
    (f (vertexX 3 1) = ρ3 ∧
      f (vertexX 3 2) = ((1 / 2 : ℝ) : ℂ) • ρ3 + ((1 / 2 : ℝ) : ℂ) • ρ21 ∧
      f (vertexX 3 3) = ((10 / 27 : ℝ) : ℂ) • ρ3 + ((16 / 27 : ℝ) : ℂ) • ρ21 + ((1 / 27 : ℝ) : ℂ) • ρ111) ∧
    (∀ r ∈ Spec 3, 0 ≤ S1 r - S21 r + 3 * P r ∧ 0 ≤ 4 * S21 r - 24 * P r ∧ 0 ≤ 27 * P r ∧
      (S1 r - S21 r + 3 * P r) + (4 * S21 r - 24 * P r) + 27 * P r = 1 ∧
      f r = ((S1 r - S21 r + 3 * P r : ℝ) : ℂ) • f (vertexX 3 1) +
        ((4 * S21 r - 24 * P r : ℝ) : ℂ) • f (vertexX 3 2) + ((27 * P r : ℝ) : ℂ) • f (vertexX 3 3)) ∧
    twirl 3 3 '' tensorPowMix (Fin 3) 3 = convexHull ℝ {f (vertexX 3 1), f (vertexX 3 2), f (vertexX 3 3)} := by sorry

end OneHalfDeFinetti
