-- Prove2me | Theorems.hex_97.hex_6b.Thm_LownerHeinzCore_operatorConvexOn_rpow_Ici
-- name    : LownerHeinzCore.operatorConvexOn_rpow_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:10.400253+00:00
-- url     : https://prove2.me/theorems/976b9abf-27f1-5785-9346-799c58a987cf
-- title:
--   Lowner Heinz Core: operator Convex On rpow Ici
-- statement:
--   Convexity of powers between one and two
--   (Carlen 2010, Theorem 2.6, third clause; proof using Lemma 2.8, formula (2.7))
--
--   For $1 \leq p \leq 2$, the
--   function $f(t)=t^p$ is operator convex.
--   \emph{Lean deviation}: stated as $x \mapsto x^p$ operator convex on $[0,\infty)$ in the
--   sense of `OperatorConvexOn`, over a unital $C^*$-algebra rather than matrices.
--
--   Proof: Carlen (2010), proof of Theorem 2.6: for $1<p<2$, Lemma 2.8 gives the integral
--   formula (2.7) with integrand
--   \[
--     A \mapsto \frac{A}{t}+\frac{t}{t+A}-I .
--   \]
--   By Lemma 2.7, in the shifted reciprocal form `operatorConvexOn_one_div_add_t_Ici`, this is a
--   sum of operator-convex functions, hence is operator convex; it is
--   only a difference of operator-monotone functions, so no monotonicity is claimed. Positive
--   weighted sums then give operator convexity of $A^p$, with endpoint cases treated separately.
--   \emph{Lean deviation}: the formal proof handles the endpoints $p=1$ (identity) and $p=2$
--   (square convexity, \texttt{operatorConvexOn\_pow\_two\_Ici}) directly. For $1<p<2$ it reduces
--   to the local lemma \texttt{convexOn\_rpow\_Ioo\_one\_two} of this file (\emph{not} a Mathlib
--   theorem): writing $p=1+q$ with $0<q<1$, it uses the continuous-functional-calculus integral
--   representation of $A^q$ and rewrites the integrand into an affine term plus a positive multiple
--   of the shifted reciprocal $x\mapsto 1/(x+t)$, whose operator convexity is
--   `operatorConvexOn_one_div_add_t_Ici`. This formalizes the integral formula (2.7) in Carlen (2010)
--   rather than avoiding it.
--
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §3 (no individual paper
--   theorem number is assigned).
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6 / Lemma 2.8 / Lemma 2.7.
--   Correspondence restricted to the exponent range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowOneTwo.lean#L393-L432
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowOneTwo.lean#L393-L432

import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.operatorConvexOn_rpow_Ici : ∀ p ∈ Set.Icc (1 : ℝ) 2,
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by sorry
