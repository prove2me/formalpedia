-- Prove2me | Theorems.hex_af.hex_d4.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_isFiniteLocallyConstant
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_isFiniteLocallyConstant
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:11.466079+00:00
-- url     : https://prove2.me/theorems/afd4e86f-c41f-5118-9d49-b6a1b83fdf45
-- title:
--   Generic local constancy of a constructible sheaf over a finite algebra
-- statement:
--   Let $R$ be noetherian, $B$ a finite reduced $R$-algebra, $p$ a minimal prime of $R$ and $G$ constructible torsion on $\operatorname{Spec}B$. There is $s\notin p$ such that $G$ is finite locally constant over the preimage of $D(s)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency.types false
variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] [IsNoetherianRing R]
  [Module.Finite R B]

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_isFiniteLocallyConstant [IsReduced B] (p : Ideal R) (hp : p ∈ minimalPrimes R)
    {G : SmallEtaleAbelianSheaf (Spec (.of B))} (hG : IsConstructibleTorsion G) :
    ∃ s ∉ p, IsFiniteLocallyConstant ((smallEtalePullback (Spec.map (CommRingCat.ofHom
      (S := Localization.Away s ⊗[R] B) Algebra.TensorProduct.includeRight.toRingHom))).obj G) := by sorry
