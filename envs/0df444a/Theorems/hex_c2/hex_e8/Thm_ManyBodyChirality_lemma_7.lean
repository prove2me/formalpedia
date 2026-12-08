-- Prove2me | Theorems.hex_c2.hex_e8.Thm_ManyBodyChirality_lemma_7
-- name    : ManyBodyChirality.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:37.04061+00:00
-- url     : https://prove2.me/theorems/c2e898b5-f131-5782-bd89-07db10dac30b
-- title:
--   Lemma 7 — the T-junction spin depends only on the anyon charges
-- statement:
--   Let $d$ be odd and $k$ coprime to $d$. Place balls $R_0,R_1,R_2,R_3$ as in Fig. 5: $p_0$ a vertex of a face $f_0$ and $p_1,p_2,p_3$ in the three $120^\circ$ sectors of $f_0$ in counterclockwise order, pairwise at distance at least $D_0$. Let $(\tilde N_1,\tilde N_2,\tilde N_3)$ and $(M_1,M_2,M_3)$ be triples of LU-string operators (depth $r$, range $s$) transporting $R_1\to R_0$, $R_0\to R_2$, $R_3\to R_0$, each along its arm (underlying Pauli string in the ball of radius $c$ around $p_0$ together with its sector), such that the products $\tilde N_2\tilde N_1:R_1\to R_2$, $\tilde N_1^\dagger\tilde N_3:R_3\to R_1$, $\tilde N_3^\dagger\tilde N_2^\dagger:R_2\to R_3$ (and likewise for the $M_j$) are LU-string operators, and suppose corresponding strings create the same anyon charges in every $R_j$ (loop stabilizers $W_{R_j}$ enclosing the balls of radius $2rs+c$ around $p_j$ within radius $\rho_1$). If $D_0$ is large enough (depending on $r,s,c,\rho_1$), then
--   $$\theta(\tilde N_1,\tilde N_2,\tilde N_3)=\theta(M_1,M_2,M_3),\qquad \theta(N_1,N_2,N_3)=\mathrm{Tr}[N_3^\dagger N_2^\dagger N_1^\dagger N_3N_2N_1\rho].$$
--
--   With Lemma 3 this shows that the topological spin is fixed by the anyon type, which yields the contradiction proving Theorem 2.
--
--   Differences from the source:
--   - generalization: the argument written for $\mathbb Z_3^{(1)}$, Section 3 focusing on odd $d$ (pp. 18, 20, 23) → every odd $d$ and every $k$ coprime to $d$; reason: the paper states the proof generalizes to all coprime $(d,k)$; for odd $d$ loop stabilizers detect every charge, as the statement's 'as measured by loop stabilizers' requires
--   - reading: a fattened string operator obtained by conjugating a Pauli string with a depth-$r$ local unitary circuit (Section 3.1 setting $U\rho U^\dagger=\rho^*$) → an LU-string operator $V^\dagger N V$, $V$ a depth-$r$ range-$s$ circuit with $V\rho V^\dagger\in\{\rho,\rho^*\}$ and $N$ a Pauli string of $V\rho V^\dagger$; reason: covers the conjugated strings of Section 3 ($V=U$) and the Pauli strings of $\rho$ ($V=1$)
--   - generalization: Pauli string operators that are truncations of loop stabilizers → Pauli operators (up to a phase) supported in a disk of the torus (a ball of radius $R$, $4R<L$) and commuting with every $S_f$ and $g_e$ whose sites avoid the endpoint balls of radius $c$; reason: the disk condition keeps the strings contractible as on the paper's plane (a non-contractible closed string commutes with every $S_f$, $g_e$ but is a logical operator of the torus, not a string); this is the property of string operators the proofs use (p. 15); it includes every truncated loop stabilizer and the products of strings combined in eq. (103)
--   - reading: $\tilde N$ and $M$ create the same anyon charges in $L$ and $R$ → equal values of $\mathrm{Tr}[W_L\,\cdot\,]$ and $\mathrm{Tr}[W_R\,\cdot\,]$ on $\tilde N\rho\tilde N^\dagger$ and $M\rho M^\dagger$; reason: the paper's measurement of charges (eq. (71))
--   - reading: the honeycomb lattice of Definition 5 (no boundary condition stated) → the honeycomb torus with $L=3(m+1)$ faces per side; reason: the paper fixes no boundary condition; $3\mid L$ keeps the face 3-colouring and the bipartition global
--   - reading: balls $R_0,\dots,R_3$ and strings as in Fig. 5 → $p_0$ on the face $f_0$, $p_1,p_2,p_3$ in its sectors $(0^\circ,120^\circ)$, $(120^\circ,240^\circ)$, $(240^\circ,360^\circ)$, underlying Pauli strings confined to the corresponding arm, all points pairwise $\ge D_0$ apart, $D_0$ existential; reason: the T-junction value depends on the cyclic order of the arms; the figure fixes it and the paper's 'balls of finite radius' leave the separation unpinned
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, pp. 29–31, Lemma 7, eqs. (102)–(105), Fig. 5

import Mathlib
import Definitions.hex_f7.hex_0f.Def_ManyBodyChirality_StringOps

open Matrix

namespace ManyBodyChirality

/-- **Lemma 7 (Topological spin)** (arXiv:2606.20472v1, pp. 29–30, eqs. (102)–(105), Fig. 5).
Odd `d`. Let `R₀, R₁, R₂, R₃` be the balls around points `p₀, p₁, p₂, p₃` placed as in Fig. 5
(`p₀` on the face `f₀`, `p₁, p₂, p₃` in the three sectors of `f₀`, counterclockwise, pairwise far
apart) and let `(Ñ₁, Ñ₂, Ñ₃)`, `(M₁, M₂, M₃)` be triples of LU-string operators transporting
`R₁ → R₀`, `R₀ → R₂`, `R₃ → R₀` along the three arms, whose products `Ñ₂Ñ₁ : R₁ → R₂`,
`Ñ₁†Ñ₃ : R₃ → R₁`, `Ñ₃†Ñ₂† : R₂ → R₃` (and likewise for `M`) are LU-string operators, and which
create the same anyon charges in every `R_j` (measured by loop stabilizers `W_{R_j}`). Then
`θ(Ñ₁, Ñ₂, Ñ₃) = θ(M₁, M₂, M₃)`. -/
theorem lemma_7 (d : ℕ) [NeZero d] (hd : Odd d) (k : ℤ) (hk : Int.gcd k d = 1) :
    ∀ r s c ρ₁ : ℕ, ∃ D₀ : ℕ, ∀ (m : ℕ) (f₀ : Face m) (p₀ p₁ p₂ p₃ : Vert m)
      (N₁ N₂ N₃ M₁ M₂ M₃ : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ)
      (F₀ F₁ F₂ F₃ : Finset (Face m)),
      p₀ ∈ faceVerts f₀ → sector3 f₀ p₁ = 1 → sector3 f₀ p₂ = 0 → sector3 f₀ p₃ = 2 →
      D₀ ≤ hdist p₀ p₁ → D₀ ≤ hdist p₀ p₂ → D₀ ≤ hdist p₀ p₃ →
      D₀ ≤ hdist p₁ p₂ → D₀ ≤ hdist p₁ p₃ → D₀ ≤ hdist p₂ p₃ →
      IsLUStringIn d k m r s c (tCorridor f₀ p₀ c 1) N₁ p₁ p₀ →
      IsLUStringIn d k m r s c (tCorridor f₀ p₀ c 0) N₂ p₀ p₂ →
      IsLUStringIn d k m r s c (tCorridor f₀ p₀ c 2) N₃ p₃ p₀ →
      IsLUString d k m r s c (N₂ * N₁) p₁ p₂ → IsLUString d k m r s c (N₁ᴴ * N₃) p₃ p₁ →
      IsLUString d k m r s c (N₃ᴴ * N₂ᴴ) p₂ p₃ →
      IsLUStringIn d k m r s c (tCorridor f₀ p₀ c 1) M₁ p₁ p₀ →
      IsLUStringIn d k m r s c (tCorridor f₀ p₀ c 0) M₂ p₀ p₂ →
      IsLUStringIn d k m r s c (tCorridor f₀ p₀ c 2) M₃ p₃ p₀ →
      IsLUString d k m r s c (M₂ * M₁) p₁ p₂ → IsLUString d k m r s c (M₁ᴴ * M₃) p₃ p₁ →
      IsLUString d k m r s c (M₃ᴴ * M₂ᴴ) p₂ p₃ →
      Encloses F₀ p₀ (2 * r * s + c) ρ₁ → Encloses F₁ p₁ (2 * r * s + c) ρ₁ →
      Encloses F₂ p₂ (2 * r * s + c) ρ₁ → Encloses F₃ p₃ (2 * r * s + c) ρ₁ →
      chargeExp d k m F₁ N₁ = chargeExp d k m F₁ M₁ →
      chargeExp d k m F₀ N₁ = chargeExp d k m F₀ M₁ →
      chargeExp d k m F₀ N₂ = chargeExp d k m F₀ M₂ →
      chargeExp d k m F₂ N₂ = chargeExp d k m F₂ M₂ →
      chargeExp d k m F₃ N₃ = chargeExp d k m F₃ M₃ →
      chargeExp d k m F₀ N₃ = chargeExp d k m F₀ M₃ →
      tJunctionSpin d k m N₁ N₂ N₃ = tJunctionSpin d k m M₁ M₂ M₃ := by sorry

end ManyBodyChirality
