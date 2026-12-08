-- Prove2me | Theorems.hex_4a.hex_f0.Thm_ManyBodyChirality_lemma_10
-- name    : ManyBodyChirality.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:21.93191+00:00
-- url     : https://prove2.me/theorems/4af00209-204a-5cc5-b5ae-143fc84609c4
-- title:
--   Lemma 10 — the tri-junction charge splits into two edge operators
-- statement:
--   Let $d$ be odd, $k$ coprime to $d$, and consider the Fig. 6 partition at scale $n\ge1$ with $\rho=\rho_{ABCD}$. Let $\tilde N_A$ be a string-like operator for $\rho$ connecting the $AB$ and $AD$ edges (Definition 10). For the tri-junction face $f$ of $A,B,D$ and the lattice edges $e_{AB}$, $e_{AD}$ of $f$ crossing the $AB$ and $AD$ edges,
--   $$\langle S_{e_{AB}}S_{e_{AD}}(S_f\otimes I)\rangle=1\qquad\text{in }(\tilde N_A\otimes I)|\Psi_\rho\rangle ,$$
--   with $S_e=g_e\otimes g_e^*$.
--
--   Differences from the source:
--   - reading: the partition of Fig. 6 ($ABCD$ an open disk, $D$ central, all pairs adjacent, $E$ the surrounding region) → the pinwheel partition at scale $n$: hexagon $|x_1|,|x_2|,|x_1+x_2|<3n+1$; $D$ the triangle $x_1>-n,x_2>-n,x_1+x_2<n$; $A,B,C$ cut off by the rays continuing its sides; reason: the figure is schematic; every interface runs through face centres along lattice lines, as in eqs. (134)–(136), and each pair of parts shares an edge
--   - encoding: the Fig. 6 geometry → scale $n\ge1$; reason: at $n=0$ the triangle $D$ is empty and the tri-junction faces do not exist
--   - reading: a string-like operator $\tilde N_A$ (Definition 10) → a unitary supported on $A$ satisfying Definition 10 for the strong generators $S_f$ and the weak generators $g_e$ and one-body boundary logicals of Observation 1; reason: the operators of Section 4 are $\tilde N_A=U_A^\dagger N_AU_A$ (eq. (133)); 'strong and weak symmetry operators' are the generators listed in Section 4.1
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 40, Lemma 10, eqs. (138)–(139)

import Mathlib
import Definitions.hex_34.hex_22.Def_ManyBodyChirality_EdgeCharges

open Matrix

namespace ManyBodyChirality

/-- **Lemma 10** (arXiv:2606.20472v1, p. 40, eqs. (138)–(139)). Fig. 6 partition at scale `n`,
odd `d`. Let `Ñ_A` be a string-like operator for `ρ = ρ_ABCD` connecting the `AB` and `AD` edges.
For the tri-junction face `f` of `A`, `B`, `D` and the lattice edges `e_AB`, `e_AD` of `f` crossing
the `AB` and `AD` edges, `⟨S_{e_AB} S_{e_AD} (S_f ⊗ I)⟩ = 1` in `(Ñ_A ⊗ I)|Ψ_ρ⟩`. -/
theorem lemma_10 (d : ℕ) [NeZero d] (hd : Odd d) (k : ℤ) (hk : Int.gcd k d = 1) (n : ℕ)
    (hn : 1 ≤ n)
    (N : Matrix (Site (fig6Region n) → ZMod d) (Site (fig6Region n) → ZMod d) ℂ)
    (hN : IsStringLike d k n N 0 1 3) :
    ∀ (f : Face (fig6Torus n)) (eAB eAD : Edge (fig6Torus n)),
      FaceParts n f {0, 1, 3} →
      blackEnd eAB ∈ faceVerts f → whiteEnd eAB ∈ faceVerts f → Crosses n eAB 0 1 →
      blackEnd eAD ∈ faceVerts f → whiteEnd eAD ∈ faceVerts f → Crosses n eAD 0 3 →
      expect (Se d k n eAB * Se d k n eAD *
          onFirst (patchFaceStab d k (fig6Region n) f)) (excited d k n N) = 1 := by sorry

end ManyBodyChirality
