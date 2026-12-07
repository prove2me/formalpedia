-- Prove2me | Theorems.hex_cc.hex_e7.Thm_CityQCom_flavor_binding
-- name    : CityQCom.flavor_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T20:20:52.704571+00:00
-- url     : https://prove2.me/theorems/cce7d68c-3f42-56d7-a814-ad48899c434b
-- title:
--   Flavor conversion: hiding of $S$ implies auxiliary-restoring binding of $\mathrm{flip}(S)$
-- statement:
--   Let $S=(\psi_0,\psi_1)$ be a canonical quantum bit commitment on $C\otimes R$ and $\mathrm{flip}(S)$ its flavor conversion (commitment register $\mathbb{C}^2\otimes R$, reveal register $C$). Let $A=(\tau,U)$ be any binding attack on $\mathrm{flip}(S)$: a unit vector $\tau$ on an auxiliary register $Z$ and a unitary $U$ on $C\otimes Z$. For a phase $\omega$, the fixed Hadamard-test distinguisher is the effect on $C$
--   $$\mathrm{had}(A,\omega)=\langle\tau|\tfrac14(2+\omega U+\bar\omega U^\dagger)|\tau\rangle.$$
--   Then $\mathrm{had}(A,\omega)$ is an effect whenever $|\omega|=1$, and
--   $$\bigl|\langle\psi'_1\otimes\tau|(1\otimes U)|\psi'_0\otimes\tau\rangle\bigr|\;\le\;\mathrm{hide}_S(\mathrm{had}(A,1))+\mathrm{hide}_S(\mathrm{had}(A,i)).$$
--
--   This is the "hiding ⇒ binding" half of the flavor conversion of Hhan, Morimae and Yamakawa, for the auxiliary-restoring binding amplitude (the amplitude of opening $1$ after committing $0$ *and* returning the auxiliary register to $\tau$). That amplitude is at most the square root of the full honest-binding advantage; this statement does not bound the full honest-binding advantage of $\mathrm{flip}(S)$ for arbitrary auxiliary registers.
-- source:
--   Hhan–Morimae–Yamakawa, EUROCRYPT 2023, https://eprint.iacr.org/2022/1375 (flavor conversion); Yan, ASIACRYPT 2022, https://eprint.iacr.org/2020/1488

import Mathlib
import Definitions.hex_34.hex_62.Def_CityQCom

namespace CityQCom

open scoped BigOperators Matrix ComplexOrder

/-- **Flavor conversion, hiding ⇒ binding** (Hhan–Morimae–Yamakawa, EUROCRYPT 2023; Yan,
ASIACRYPT 2022). For every valid canonical commitment `S` and every valid binding attack
`A` on the converted commitment `flip S` (acting on its reveal register `C` and an auxiliary
register), the two Hadamard tests `hadEffect A 1`, `hadEffect A i` are effects on `C`, and
the auxiliary-restoring binding amplitude of `A` against `flip S` is at most the sum of
their hiding advantages against `S`.
Only the auxiliary-restoring amplitude is bounded; it is at most `√(bindAdv (flip S) A)`,
and this theorem does not bound the full honest-binding advantage of `flip S`. -/
theorem flavor_binding {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (S : Commitment C R) (hS : S.IsValid) (A : BindAttack C) (hA : A.IsValid) :
    (∀ ω : ℂ, ‖ω‖ = 1 → IsEffect (hadEffect A ω)) ∧
      ‖restoreAmp (flip S) A‖ ≤ hideAdv S (hadEffect A 1) + hideAdv S (hadEffect A Complex.I) := by
  sorry

end CityQCom
