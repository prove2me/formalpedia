-- Prove2me | Theorems.hex_cd.hex_d0.Thm_LownerHeinzCore_operatorConvexOn_one_div_add_t_Ici
-- name    : LownerHeinzCore.operatorConvexOn_one_div_add_t_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:48.560322+00:00
-- url     : https://prove2.me/theorems/cdd0be1b-52d9-581f-bad7-4b868b26b864
-- title:
--   Lowner Heinz Core: operator Convex On one div add t Ici
-- statement:
--   Shifted reciprocal operator convexity
--   (Carlen 2010, proof of Theorem 2.6, shifted form of Lemma 2.7; integrand of Lemma 2.8, formula
--   (2.5))
--
--   By Lemma 2.7, the map
--   $A \mapsto -(t+A)^{-1}$ is operator concave; equivalently,
--   $A \mapsto (t+A)^{-1}$ is operator convex. This is the shifted reciprocal used in the
--   integrands (2.5) and (2.6).
--   \emph{Lean deviation}: this node states the translated form as
--   $x \mapsto 1/(x+t)$ operator convex on $[0,\infty)$ in the sense of
--   `OperatorConvexOn`.
--
--   This reduces to
--   `operatorConvexOn_one_div_Ioi` by shifting.
--
--   Proof: Carlen (2010): translate Lemma 2.7 by replacing $A$ with $tI+A$, so that the
--   operator convexity of $u \mapsto u^{-1}$ gives the operator convexity of
--   $A \mapsto (t+A)^{-1}$.
--   \emph{Lean deviation}: the formal proof reduces to `operatorConvexOn_one_div_Ioi` after proving
--   that the spectral shift by $t>0$ moves $[0,\infty)$ into $(0,\infty)$, then rewrites the
--   shifted functional calculus to the inverse on the shifted element.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6 / Lemma 2.7. Correspondence restricted to
--   the exponent range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L511-L595
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L511-L595

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.operatorConvexOn_one_div_add_t_Ici :
  ∀ t : ℝ, 0 < t →
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 / (x + t)) := by sorry
