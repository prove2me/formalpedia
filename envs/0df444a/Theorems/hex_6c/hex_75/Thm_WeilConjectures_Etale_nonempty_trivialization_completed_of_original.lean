-- Prove2me | Theorems.hex_6c.hex_75.Thm_WeilConjectures_Etale_nonempty_trivialization_completed_of_original
-- name    : WeilConjectures.Etale.nonempty_trivialization_completed_of_original
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:42:14.570438+00:00
-- url     : https://prove2.me/theorems/6c75cd98-bd2f-5687-9d09-11924ffbc93f
-- title:
--   A level zero splitting over $V'$ gives a level zero trivialization over $\hat U$
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. $e_C$ is a ring isomorphism from the $t$-adic completion of $A\langle t\rangle$ to $A[[t]]$ compatible with truncations modulo $t^n$; it gives a ring map $A\langle t\rangle\to A[[t]]$ (Lean `formalCompletionMap`), and $\hat U\subseteq\operatorname{Spec}A[[t]]$ (Lean `completedOpen A V e_C`) is the preimage of $V'$. A `TruncationComparison` consists of compatible isomorphisms $A\langle t\rangle/(t^{m+1})\cong A[[t]]/(t^{m+1})$ and $\hat U_m\cong V'_m$. Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. Let $A$ be local, $V$ open, a `TruncationComparison` given, and $\pi:W\to V'$ étale whose base change to the level-zero subscheme of $V'$ is split with $r$ sheets. Then the base change of $W$ to $\hat U$ has a level $0$ trivialization of rank $r$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.nonempty_trivialization_completed_of_original (A : Type) [CommRing A] [IsLocalRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (tc : TruncationComparison A V eC)
    {Vprime : Scheme.{0}} (π : Vprime ⟶ (originalOpen A V).toScheme) [Etale π] (r : ℕ)
    (h0 : Nonempty ((smallEtaleBaseChange (pullback.fst (originalOpen A V).ι
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Polynomial.henselianPowerIdeal A (0 + 1))))))).obj
        (MorphismProperty.Over.mk ⊤ π inferInstance) ≅ splitObject (originalLevel A V 0) r)) :
    letI : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
      (formalCompletionMap A eC).toAlgebra
    Nonempty (Trivialization (completedOpen A V eC) (completedObject (S := PowerSeries A) π) r 0) := by sorry
