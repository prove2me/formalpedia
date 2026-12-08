-- Prove2me | Theorems.hex_6d.hex_5e.Thm_ManyBodyChirality_lemma_4
-- name    : ManyBodyChirality.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:34.068577+00:00
-- url     : https://prove2.me/theorems/6d5eba56-5e5b-504a-b5e1-3a791045e3a9
-- title:
--   Lemma 4 — anyon concentration by a factorized unitary $U_L\otimes U_R$
-- statement:
--   Let $d$ be odd and $k$ coprime to $d$. Let $\tilde N$ and $M$ be LU-string operators of depth $r$ and gate range $s$ for the $\mathbb Z_d^{(k)}$ state $\rho$ with the same endpoints $p,q$ that create the same anyon charges, as measured by loop stabilizers $W_L,W_R$ enclosing the balls of radius $2rs+c$ around the endpoints. There is $\rho_0$ such that for balls $L,R$ of any radius $\rho_2\ge\rho_0$ around $p,q$ and endpoints far enough apart, there are unitaries $U_L$ supported on $L$ and $U_R$ supported on $R$ with
--   $$(U_L\otimes U_R)\,\tilde N\rho=M\rho\qquad\text{and}\qquad\big((U_L\otimes U_R)\tilde N\otimes I\big)|\Psi_\rho\rangle=(M\otimes I)|\Psi_\rho\rangle .$$
--
--   The anyons created by an LU-string can be concentrated locally into those of a Pauli string, which makes the topological spin depend only on the charge (Lemma 7).
--
--   Differences from the source:
--   - generalization: the argument written for $\mathbb Z_3^{(1)}$, Section 3 focusing on odd $d$ (pp. 18, 20, 23) → every odd $d$ and every $k$ coprime to $d$; reason: the paper states the proof generalizes to all coprime $(d,k)$; for odd $d$ loop stabilizers detect every charge, as the statement's 'as measured by loop stabilizers' requires
--   - reading: a fattened string operator obtained by conjugating a Pauli string with a depth-$r$ local unitary circuit (Section 3.1 setting $U\rho U^\dagger=\rho^*$) → an LU-string operator $V^\dagger N V$, $V$ a depth-$r$ range-$s$ circuit with $V\rho V^\dagger\in\{\rho,\rho^*\}$ and $N$ a Pauli string of $V\rho V^\dagger$; reason: covers the conjugated strings of Section 3 ($V=U$) and the Pauli strings of $\rho$ ($V=1$)
--   - generalization: Pauli string operators that are truncations of loop stabilizers → Pauli operators (up to a phase) supported in a disk of the torus (a ball of radius $R$, $4R<L$) and commuting with every $S_f$ and $g_e$ whose sites avoid the endpoint balls of radius $c$; reason: the disk condition keeps the strings contractible as on the paper's plane (a non-contractible closed string commutes with every $S_f$, $g_e$ but is a logical operator of the torus, not a string); this is the property of string operators the proofs use (p. 15); it includes every truncated loop stabilizer and the products of strings combined in eq. (103)
--   - reading: balls $L$, $R$ of radius $2r$ (depth units) and 'sufficiently long' strings → balls of radius $2rs+c$ in honeycomb graph distance ($s$ the gate range, $c$ the endpoint radius of the underlying string) and endpoints at distance $\ge D_0$ for some $D_0$ depending on $r,s,c$ and the outer radius $\rho_1$ of the loops; reason: the paper never pins these constants (proof p. 23 uses radii $\sim3r$, $\sim4r$); they are quantified existentially
--   - reading: loop stabilizers $W_L$, $W_R$ enclosing the balls → $W_F=\prod_{f\in F}S_f$ with $F$ containing every face meeting the ball and contained in the ball of radius $\rho_1$ (any $\rho_1$); reason: definition of 'enclosing' on the lattice
--   - reading: balls $L$, $R$ chosen 'by enlarging $L$ and $R$ if necessary' (proof of Lemma 5, p. 26) → every pair of balls of radius $\rho_2\ge\rho_0$, for some $\rho_0$ depending on $r,s,c$; reason: the slightly smaller balls $L_-$, $R_-$ of the proof must fit inside $L$, $R$
--   - reading: $\tilde N$ and $M$ create the same anyon charges in $L$ and $R$ → equal values of $\mathrm{Tr}[W_L\,\cdot\,]$ and $\mathrm{Tr}[W_R\,\cdot\,]$ on $\tilde N\rho\tilde N^\dagger$ and $M\rho M^\dagger$; reason: the paper's measurement of charges (eq. (71))
--   - reading: the honeycomb lattice of Definition 5 (no boundary condition stated) → the honeycomb torus with $L=3(m+1)$ faces per side; reason: the paper fixes no boundary condition; $3\mid L$ keeps the face 3-colouring and the bipartition global
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 24, Lemma 4, eqs. (71)–(73)

import Mathlib
import Definitions.hex_f7.hex_0f.Def_ManyBodyChirality_StringOps

open Matrix

namespace ManyBodyChirality

/-- **Lemma 4 (Anyon concentration)** (arXiv:2606.20472v1, p. 24, eqs. (71)–(73)). Odd `d`. Let
`Ñ` and `M` be LU-string operators for the `ℤ_d^{(k)}` state `ρ` with the same endpoints `p`, `q`
that create the same anyon charges, as measured by loop stabilizers `W_L`, `W_R` enclosing the
balls of radius `2rs + c` around the endpoints. For balls `L`, `R` around the endpoints that are
large enough and far enough apart, there are unitaries `U_L` supported on `L` and `U_R` supported
on `R` with `(U_L ⊗ U_R) Ñ ρ = M ρ`, equivalently `((U_L ⊗ U_R) Ñ ⊗ I)|Ψ_ρ⟩ = (M ⊗ I)|Ψ_ρ⟩`. -/
theorem lemma_4 (d : ℕ) [NeZero d] (hd : Odd d) (k : ℤ) (hk : Int.gcd k d = 1) :
    ∀ r s c : ℕ, ∃ ρ₀ : ℕ, ∀ ρ₁ ρ₂ : ℕ, ρ₀ ≤ ρ₂ → ∃ D₀ : ℕ,
      ∀ (m : ℕ) (Nt M : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (p q : Vert m),
      IsLUString d k m r s c Nt p q → IsLUString d k m r s c M p q → D₀ ≤ hdist p q →
      ∀ FL FR : Finset (Face m), Encloses FL p (2 * r * s + c) ρ₁ →
        Encloses FR q (2 * r * s + c) ρ₁ →
        chargeExp d k m FL Nt = chargeExp d k m FL M →
        chargeExp d k m FR Nt = chargeExp d k m FR M →
        ∃ UL UR : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ,
          UL ∈ Matrix.unitaryGroup (Vert m → ZMod d) ℂ ∧
          UR ∈ Matrix.unitaryGroup (Vert m → ZMod d) ℂ ∧
          IsSupportedOn UL (ball p ρ₂) ∧ IsSupportedOn UR (ball q ρ₂) ∧
          UL * UR * Nt * rho d k m = M * rho d k m ∧
          onFirst (UL * UR * Nt) *ᵥ canonPurif (rho d k m) =
            onFirst M *ᵥ canonPurif (rho d k m) := by sorry

end ManyBodyChirality
