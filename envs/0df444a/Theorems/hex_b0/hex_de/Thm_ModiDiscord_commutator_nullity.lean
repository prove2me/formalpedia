-- Prove2me | Theorems.hex_b0.hex_de.Thm_ModiDiscord_commutator_nullity
-- name    : ModiDiscord.commutator_nullity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:59.607634+00:00
-- url     : https://prove2.me/theorems/b0dec50d-3b2f-51dd-9dae-7d50f711d842
-- title:
--   Sec. IV.C.2 — commutator nullity condition: $D(B|A)=0$ iff one basis of $A$ diagonalises all $\langle b|\rho_{AB}|b'\rangle$ iff they pairwise commute
-- statement:
--   For every finite-dimensional state $\rho_{AB}$ and every orthonormal basis $\{|b\rangle\}$ of $B$, let $\rho_{A|bb'}=\langle b|\rho_{AB}|b'\rangle$ (operators on $A$). Then
--   $$D(B|A)=0\iff\exists\text{ an orthonormal basis }\{|a\rangle\}\text{ of }A\text{ with }\langle a|\rho_{A|bb'}|a'\rangle=0\ (a\ne a')\text{ for all }b,b',$$
--   and $D(B|A)=0$ iff $[\rho_{A|b_1b_2},\rho_{A|b_3b_4}]=0$ for all $b_1,b_2,b_3,b_4$. Here $D(B|A)$ is the discord with the measurement on $A$, minimised over all finite-outcome POVMs (Eq. (7)).
--
--   Differences from the source:
--   - reading: the operators ρ_{A|bb'} commute → every pair of blocks commutes, Commute (ρ_{A|b₁b₂}) (ρ_{A|b₃b₄}) for all b₁…b₄, including [ρ_{A|bb'}, ρ_{A|b'b}] = 0; reason: the blocks with b ≠ b' are not Hermitian; the page's proof uses exactly these commutators (normality, then pairwise commutation)
--   - encoding: a basis {|a⟩} which simultaneously diagonalizes all ρ_{A|bb'} → an orthonormal basis e of A with ⟨e_a|ρ_{A|bb'}|e_{a'}⟩ = 0 for a ≠ a'; reason: the definition of diagonal in a basis; same instances
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. IV.C.2 (commutator nullity condition), p. 27

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Commutator nullity condition** (Modi et al., arXiv:1112.6238v3, Sec. IV.C.2, p. 27). For a
finite-dimensional state `ρ_AB` and an arbitrary orthonormal basis `{|b⟩}` of `B`, write
`ρ_{A|bb'} = ⟨b|ρ_AB|b'⟩` for the operators on `A`. Then `D(B|A) = 0` iff one orthonormal basis
`{|a⟩}` of `A` diagonalises every `ρ_{A|bb'}`, iff the operators `ρ_{A|bb'}` pairwise commute.
`D(B|A)` is the discord with the measurement on `A`, minimised over all finite-outcome POVMs
(Eq. (7)). -/
theorem commutator_nullity {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) :
    (discord ρ = 0 ↔ ∃ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A), ∀ (b b' : B) (a a' : A),
        a ≠ a' → (fun i => star (e a i)) ⬝ᵥ (blockA ρ f b b' *ᵥ fun i => e a' i) = 0) ∧
    (discord ρ = 0 ↔ ∀ b₁ b₂ b₃ b₄ : B, Commute (blockA ρ f b₁ b₂) (blockA ρ f b₃ b₄)) := by sorry

end ModiDiscord
