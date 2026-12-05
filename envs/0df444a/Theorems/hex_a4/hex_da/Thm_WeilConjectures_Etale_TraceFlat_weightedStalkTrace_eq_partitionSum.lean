-- Prove2me | Theorems.hex_a4.hex_da.Thm_WeilConjectures_Etale_TraceFlat_weightedStalkTrace_eq_partitionSum
-- name    : WeilConjectures.Etale.TraceFlat.weightedStalkTrace_eq_partitionSum
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:26:52.045183+00:00
-- url     : https://prove2.me/theorems/a4dadc02-73df-593f-8ee0-2c63bd29f131
-- title:
--   The weighted stalk trace over a partition of the fibre
-- statement:
--   Let $f:X\to Y$ be a finite morphism of schemes (universe $0$), $s$ a geometric point with algebraically closed field, $F$ on $Y_{ét}$, and the fibre points over $s$ partitioned into finite blocks $J_i$. If the weights in block $i$ sum to $d_i$ and all components of a germ $a$ in block $i$ equal $b_i$, the weighted stalk trace of $a$ is $\sum_id_i\,b_i$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)

theorem WeilConjectures.Etale.TraceFlat.weightedStalkTrace_eq_partitionSum {I : Type*} [Finite I] {J : I → Type*}
    [∀ i, Finite (J i)] (e : (Σ i, J i) ≃ FibPt f s)
    (a : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward f).obj ((smallEtalePullback f).obj F))))
    (b : I → ToType ((Scheme.pointSmallEtale s).sheafFiber.obj F))
    (d : I → ℕ)
    (hw : ∀ i, (∑ᶠ j : J i, fibreWeight f s (e ⟨i, j⟩)) = d i)
    (hb : ∀ i (j : J i), traceComponent f s F (e ⟨i, j⟩) a = b i) :
    weightedStalkTrace f s F (fibreWeight f s) a = ∑ᶠ i, d i • b i := by sorry
