-- Prove2me | Theorems.hex_a5.hex_b5.Thm_WeilConjectures_P1Proper_Assembly_killsH1n_biproduct
-- name    : WeilConjectures.P1Proper.Assembly.killsH1n_biproduct
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:10:33.848399+00:00
-- url     : https://prove2.me/theorems/a5b52aff-ef13-5935-b7c6-309d2ba34f0b
-- title:
--   Killing classes is stable under finite direct sums
-- statement:
--   For $i:Z\to X$ and $n\in\mathbb N$, `KillsH1n i n G` says: every class $\xi\in H^1(Z,i^*G)$ is killed by $i^*m$ for some monomorphism $m:G\to G'$ with $nG'=0$. If `KillsH1n i n` holds for $G_1,\dots,G_r$, it holds for $\bigoplus_lG_l$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H) and its proof, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ab.hex_6a.Def_WeilConjectures_P1Proper_AssemblyKill

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.Assembly
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {X Z : Scheme.{0}} (i : Z ⟶ X) (n : ℕ)
attribute [local instance] WeilConjectures.P1Proper.Assembly.hasFiniteBiproducts_sheafA

theorem WeilConjectures.P1Proper.Assembly.killsH1n_biproduct {r : ℕ} (f : Fin r → SmallEtaleAbelianSheaf X)
    (hf : ∀ l, KillsH1n i n (f l)) : KillsH1n i n (⨁ f) := by sorry
