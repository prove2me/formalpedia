-- Prove2me | Theorems.hex_9a.hex_a9.Thm_WeilConjectures_PoincareDuality_TraceFK_existsUnique_generatorTraceGlue
-- name    : WeilConjectures.PoincareDuality.TraceFK.existsUnique_generatorTraceGlue
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:26.204186+00:00
-- url     : https://prove2.me/theorems/9aa90d67-4611-5fe8-ac55-25e2d329c92b
-- title:
--   Gluing traces on a presentation
-- statement:
--   Here `compactH j r` $=H^r(P,j_!-)$ is compactly supported cohomology on $U$, and the generator sheaves are $a_!A$ for $a:V\to U$ étale. For $U$ smooth of dimension $d$ in a proper locally projective $P$ over an algebraically closed field, given a presentation of $V$ as a coequalizer of coproducts of generator sheaves, compatible traces on the generators glue uniquely to a trace on $H^{2d}_c(U,V)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.existsUnique_generatorTraceGlue
    (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p]
    (hproj : TraceFormula.Additivity.LocallyProjective K p)
    (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]
    {I J : Type} {G : I → SmallEtaleAbelianSheaf U}
    {F : J → SmallEtaleAbelianSheaf U} [HasCoproduct G] [HasCoproduct F]
    {V : SmallEtaleAbelianSheaf U}
    (s t : J → I) (l : ∀ k, F k ⟶ G (s k)) (r : ∀ k, F k ⟶ G (t k))
    (v : ∀ i, G i ⟶ V)
    (h : Sigma.desc (fun k ↦ l k ≫ Sigma.ι G (s k)) ≫ Sigma.desc v =
      Sigma.desc (fun k ↦ r k ≫ Sigma.ι G (t k)) ≫ Sigma.desc v)
    (hc : IsColimit (Cofork.ofπ (Sigma.desc v) h))
    (N : ℕ) (hF : ℓ ^ N • 𝟙 (∐ F) = 0) (hG : ℓ ^ N • 𝟙 (∐ G) = 0)
    {A : Ab.{1}} (u : ∀ i, (compactH j (2 * d)).obj (G i) ⟶ A)
    (hu : ∀ k, (compactH j (2 * d)).map (l k) ≫ u (s k) =
      (compactH j (2 * d)).map (r k) ≫ u (t k)) :
    ∃! τ : (compactH j (2 * d)).obj V ⟶ A,
      ∀ i, (compactH j (2 * d)).map (v i) ≫ τ = u i := by sorry
