-- Prove2me | Theorems.hex_ac.hex_41.Thm_WeilConjectures_CurveTrace_finite_open_lcc
-- name    : WeilConjectures.CurveTrace.finite_open_lcc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:59.868765+00:00
-- url     : https://prove2.me/theorems/ac41d937-6df0-4671-8982-8962c230cec6
-- title:
--   Extension by zero of a finite locally constant sheaf from an open of a curve has finite cohomology
-- statement:
--   Let $X$ be integral, proper and smooth of relative dimension $1$ over an algebraically closed $k$ (universe $0$), $i:Z\to X$ a closed immersion with $Z$ finite over $k$, $j$ its open complement and $n$ invertible in $k$. For every finite locally constant sheaf $L$ on $X\setminus Z$ killed by $n$ and every $q$, $H^q(X,j_!L)$ is finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.9 (tag 03SD): the statements of Situation 83.1 for $j_!G$, $G$ finite locally constant on a connected open, p. 155. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X Z : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.CurveTrace.finite_open_lcc (n : ℕ) (hn : (n : k) ≠ 0) :
    ∀ (L : SmallEtaleAbelianSheaf (openCompl i).toScheme), IsFiniteLocallyConstant L →
      n • 𝟙 L = 0 → ∀ q : ℕ, Finite (((shriek (jCompl i)).obj L).H q) := by sorry
