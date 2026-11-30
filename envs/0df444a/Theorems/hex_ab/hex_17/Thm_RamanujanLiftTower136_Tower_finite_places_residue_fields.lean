-- Prove2me | Theorems.hex_ab.hex_17.Thm_RamanujanLiftTower136_Tower_finite_places_residue_fields
-- name    : RamanujanLiftTower136.Tower.finite_places_residue_fields
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:07:09.870746+00:00
-- url     : https://prove2.me/theorems/ab177c26-9a99-5df9-a27a-4f49e1c7f54b
-- title:
--   §3: finite places of $F$ have finite residue fields of order $N(R)$
-- statement:
--   This records the basic facts about finite places of $F=\mathbb Q(\sqrt{17})$ used throughout Section 3 of the paper, where a finite place is a nonzero prime ideal $R\subset\mathcal O_F$, its residue field is $\mathcal O_F/R$, and $R$ lies above the rational prime $\ell$ when $R\cap\mathbb Z=\ell\mathbb Z$.
--
--   **Statement.**
--
--   1. **Finite index.** Every nonzero ideal $R\subseteq\mathcal O_F$ has finite index, and its absolute norm is that index:
--   $$N(R)=|\mathcal O_F/R|<\infty .$$
--
--   2. **Residue fields.** A nonzero ideal $R$ is prime if and only if $\mathcal O_F/R$ is a field. In particular the residue field $k_R=\mathcal O_F/R$ at a finite place is a finite field of order $N(R)$.
--
--   3. **Lying above $\ell$.** For a prime ideal $R$ and a rational prime $\ell$,
--   $$R\cap\mathbb Z=\ell\mathbb Z\iff \ell\in R .$$
--
--   These facts justify speaking of the places $Q$ (above $2$) and $P$ (above $p$), of residue fields $\mathbb F_{N(R)}$, and of local completions with finite residue fields when the paper sets up the adelic groups $\hat D^\times$ and the open compact subgroups $U_n$.
--
--   **Formalization Note** $R\cap\mathbb Z$ is expressed as the preimage of $R$ under $\mathbb Z\to\mathcal O_F$, and the absolute norm is Mathlib's `Ideal.absNorm`.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3 (arithmetic setup): finite places R of F = Q(√17), residue fields O_F/R of order N(R), places Q above 2 and P above p.

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace RamanujanLiftTower136.Tower
theorem finite_places_residue_fields :
    (∀ R : Ideal OF, R ≠ ⊥ → Finite (OF ⧸ R) ∧ Ideal.absNorm R = Nat.card (OF ⧸ R)) ∧
    (∀ R : Ideal OF, R ≠ ⊥ → (R.IsPrime ↔ IsField (OF ⧸ R))) ∧
    (∀ R : Ideal OF, R.IsPrime → ∀ ℓ : ℕ, ℓ.Prime →
      (R.comap (Int.castRingHom OF) = Ideal.span {(ℓ : ℤ)} ↔ (ℓ : OF) ∈ R)) := by sorry
end RamanujanLiftTower136.Tower
