-- Prove2me | Theorems.hex_87.hex_1d.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_pGroup
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_pGroup
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:44.569213+00:00
-- url     : https://prove2.me/theorems/871dcd6a-ad28-5a45-a424-d5f795d384c6
-- title:
--   Cohomological dimension over a field with ℓ-group Galois trivialization
-- statement:
--   Let $M/E$ be finite Galois with $\ell$-group Galois group, and assume $H^{m+2}(\operatorname{Spec}E,\mathbb Z/\ell)=0$ for all $m$. Then for every $n$, every sheaf $N$ on $\operatorname{Spec}E$ killed by $\ell$ whose restriction to $\operatorname{Spec}M$ is constant with finite value $A$ of order at most $n$ satisfies $H^{m+2}(\operatorname{Spec}E,N)=0$ for all $m$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_73.hex_04.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroup

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
set_option maxHeartbeats 1600000

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_pGroup (ℓ : ℕ) [Fact ℓ.Prime] (hP : IsPGroup ℓ Gal(M/E))
    (hK : ∀ m, Subsingleton ((constZN (SpecK E) ℓ).H (m + 2))) :
    ∀ (n : ℕ) (N : SmallEtaleAbelianSheaf (SpecK E)) (A : Ab.{1}) [Finite (ToType A)],
      Nat.card (ToType A) ≤ n → Nonempty ((restr (jM E M)).obj N ≅ LC A) → ℓ • 𝟙 N = 0 →
      ∀ m, Subsingleton (N.H (m + 2)) := by sorry
