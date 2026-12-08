-- Prove2me | Theorems.hex_68.hex_f4.Thm_LatticeLindbladSim_lemma_3_6
-- name    : LatticeLindbladSim.lemma_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:14.742735+00:00
-- url     : https://prove2.me/theorems/68f45516-3658-53ed-a156-3793a42b28ab
-- title:
--   Lemma 3.6 — HHKL three-region splitting identity for the dilated evolution, with exact double-integral remainder
-- statement:
--   Let $\mathcal L$ obey Eqs. (1)–(2), $0\le s\le t$, and let $A,B,C\subseteq[1:N]$ be disjoint site sets with $d(A,C)\ge2$. Then $\mathcal U_{A\cup B\cup C}(t,s)-\mathcal U_{A\cup B}(t,s)\mathcal U_B(s,t)\mathcal U_{B\cup C}(t,s)=\int_s^t\int_s^\tau\mathcal V_{A,B,C}(t,s,\tau,\tau')[\mathcal H^{(\partial)}_{A,B}(\tau'),\mathcal U_B(\tau',\tau)\mathcal H^{(\partial)}_{B,C}(\tau)\mathcal U_B(\tau,\tau')]\tilde{\mathcal V}_{A,B,C}(t,s,\tau,\tau')\,d\tau'd\tau$ as super-operators ($\mathcal U=U\cdot U^\dagger$, $\mathcal H=[H,\cdot]$), with $H^{(\partial)}_{X,Y}=H_{X\cup Y}-H_X-H_Y$, $V=U_{A\cup B}(t,s)U_B(s,t)U_{B\cup C}(t,\tau)U_B(\tau,s)U_{A\cup B}(s,\tau')$ and $\tilde V=U_{A\cup B}(\tau',\tau)U_{A\cup B\cup C}(\tau,s)$ (Eq. (26)). Stated weakly: both sides applied to $|u\otimes e(f)\rangle\langle v\otimes e(g)|$ and paired with exponential vectors $w\otimes e(k)$, $z\otimes e(l)$ agree, the integrand being, for $s\le\tau'<\tau\le t$, the limit as $\eta\to0^+$ of the expression with the fields smeared against symmetric boxes of width $2\eta$, integrable in $\tau'$ and in $\tau$.
--
--   Differences from the source:
--   - reading: the pointwise fields a_{α,e}(τ), a†_{α,e}(τ) inside H_e(τ) with the symmetric δ of Eq. (6) (Θ = ±1/2 at endpoints of a propagator window) → the fields smeared against the symmetric box (2η)⁻¹1_{[τ−η,τ+η]} (fieldH, annV, creV, characterized on exponential vectors) and the limit η → 0⁺, whose existence is part of the conclusion; reason: the pointwise expression has no meaning as an operator; the symmetric box is the symmetric δ-function of Eq. (6) (half of the box lies inside a window that ends at τ), and since the two fields belong to different edges no δ(0) arises; the left side is a bounded super-operator, so the identity is tested on rank-one inputs |u⊗e(f)⟩⟨v⊗e(g)| and exponential vectors, a total set (the brief's weak sense); the diagonal τ' = τ has measure zero
--   - encoding: d(A,C) ≥ 2 for site sets → |a − c| ≥ 2 for all a ∈ A, c ∈ C (vacuous if A or C is empty); reason: the distance of site sets is the minimum site distance
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
-- source:
--   arXiv:2609.36203v1, Lemma 3.6, p. 9

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation

set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace

namespace LatticeLindbladSim

/-- **Lemma 3.6** (arXiv:2609.36203v1, pp. 9–10). Let `0 ≤ s ≤ t` and let `A, B, C` be disjoint site sets with
`d(A, C) ≥ 2`. Then, as super-operators (`𝓤 = U·U†`, `𝓗 = [H, ·]`),
`𝓤_{A∪B∪C}(t,s) − 𝓤_{A∪B}(t,s)𝓤_B(s,t)𝓤_{B∪C}(t,s)
  = ∫_s^t ∫_s^τ 𝓥(t,s,τ,τ') [𝓗^(∂)_{A,B}(τ'), 𝓤_B(τ',τ)𝓗^(∂)_{B,C}(τ)𝓤_B(τ,τ')] 𝓥̃(t,s,τ,τ') dτ' dτ`
with `V = U_{A∪B}(t,s)U_B(s,t)U_{B∪C}(t,τ)U_B(τ,s)U_{A∪B}(s,τ')`, `Ṽ = U_{A∪B}(τ',τ)U_{A∪B∪C}(τ,s)` (Eq. (26)) and
`H^(∂)_{X,Y} = H_{X∪Y} − H_X − H_Y`. Rigorous form: applied to `|u ⊗ e(f)⟩⟨v ⊗ e(g)|` and paired with
exponential vectors, the integrand is the limit as `η → 0⁺` of the same expression with the fields
smeared against symmetric boxes of width `2η` (the symmetric δ of Eq. (6)); this limit exists for
`s ≤ τ' < τ ≤ t`, is integrable, and the iterated integral equals the left side. -/
theorem lemma_3_6 (d n : ℕ) (D : LindbladData n d) (hD : D.Admissible)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : TestFn (Field n d) → F) (he : IsFockRealization e)
    (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (hU : IsHPFamily D e U)
    (A B C : Finset (Fin (n + 1))) (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C)
    (hdist : ∀ a ∈ A, ∀ c ∈ C, 2 ≤ |(a : ℤ) - c|)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (u v w z : Sys (n + 1) d → ℂ) (f g k l : TestFn (Field n d)) :
    let UX (X : Finset (Fin (n + 1))) (a b : ℝ) := U (edgesOf X) a b
    let ρ : RankOnes (Sys (n + 1) d) F := [(prodVec u (e f), prodVec v (e g))]
    let χ₁ := prodVec w (e k)
    let χ₂ := prodVec z (e l)
    let integrand (η τ τ' : ℝ) : ℂ :=
      RankOnes.pair
        (RankOnes.ad ((UX (A ∪ B) t s).comp ((UX B s t).comp ((UX (B ∪ C) t τ).comp
            ((UX B τ s).comp (UX (A ∪ B) s τ')))))
          (RankOnes.nested (fieldH D e (boundaryEdges A B) τ' η) (UX B τ' τ) (UX B τ τ')
            (fieldH D e (boundaryEdges B C) τ η)
            (RankOnes.ad ((UX (A ∪ B) τ' τ).comp (UX (A ∪ B ∪ C) τ s)) ρ))) χ₁ χ₂
    ∃ G : ℝ → ℝ → ℂ,
      (∀ τ τ', s ≤ τ' → τ' < τ → τ ≤ t →
        Tendsto (fun η => integrand η τ τ') (𝓝[>] 0) (𝓝 (G τ τ'))) ∧
      (∀ τ, s ≤ τ → τ ≤ t → IntervalIntegrable (G τ) MeasureTheory.volume s τ) ∧
      IntervalIntegrable (fun τ => ∫ τ' in s..τ, G τ τ') MeasureTheory.volume s t ∧
      RankOnes.pair (RankOnes.ad (UX (A ∪ B ∪ C) t s) ρ) χ₁ χ₂ -
          RankOnes.pair (RankOnes.ad ((UX (A ∪ B) t s).comp ((UX B s t).comp (UX (B ∪ C) t s))) ρ)
            χ₁ χ₂ =
        ∫ τ in s..t, ∫ τ' in s..τ, G τ τ' := by sorry

end LatticeLindbladSim
