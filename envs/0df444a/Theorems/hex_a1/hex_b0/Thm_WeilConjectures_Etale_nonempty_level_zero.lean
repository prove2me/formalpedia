-- Prove2me | Theorems.hex_a1.hex_b0.Thm_WeilConjectures_Etale_nonempty_level_zero
-- name    : WeilConjectures.Etale.nonempty_level_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:01.194488+00:00
-- url     : https://prove2.me/theorems/a1b07317-c474-5b18-81f0-c4b61d42b133
-- title:
--   The level zero subscheme of $\hat U$ is nonempty
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. $e_C$ is a ring isomorphism from the $t$-adic completion of $A\langle t\rangle$ to $A[[t]]$ compatible with truncations modulo $t^n$; it gives a ring map $A\langle t\rangle\to A[[t]]$ (Lean `formalCompletionMap`), and $\hat U\subseteq\operatorname{Spec}A[[t]]$ (Lean `completedOpen A V e_C`) is the preimage of $V'$. A `TruncationComparison` consists of compatible isomorphisms $A\langle t\rangle/(t^{m+1})\cong A[[t]]/(t^{m+1})$ and $\hat U_m\cong V'_m$. Let $A$ be a henselian local domain, $V$ open with complement of codimension $\ge2$, and a `TruncationComparison` given. Then $\hat U_0$ is nonempty.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_65.hex_77.Def_Polynomial_HenselianPowerSeriesCompletion
import Definitions.hex_dc.hex_9b.Def_Polynomial_PolynomialPowerQuotients
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.nonempty_level_zero (A : Type) [CommRing A] [HenselianLocalRing A] [IsDomain A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (tc : TruncationComparison A V eC) :
    letI : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
      (formalCompletionMap A eC).toAlgebra
    Nonempty (level (completedOpen A V eC) 0) := by sorry
