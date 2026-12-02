-- Prove2me | Theorems.hex_d6.hex_c7.Thm_LownerHeinzCore_operatorConvexOn_one_div_Ioi
-- name    : LownerHeinzCore.operatorConvexOn_one_div_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:30.669087+00:00
-- url     : https://prove2.me/theorems/d6c778fb-f2ce-5ba6-859b-6ed0a7d2fb45
-- title:
--   Lowner Heinz Core: operator Convex On one div Ioi
-- statement:
--   Reciprocal operator convexity
--   (Carlen 2010, Lemma 2.7, operator-convexity part)
--
--   The function $f(t)=t^{-1}$ is operator convex,
--   and the function $f(t)=-t^{-1}$ is operator monotone.
--   \emph{Lean deviation}: this node records the convexity part as $x \mapsto 1/x$ operator
--   convex on $(0,\infty)$ in the sense of `OperatorConvexOn`, over a unital
--   $C^*$-algebra rather than matrices.
--
--   Proof: Carlen (2010), proof of Lemma 2.7: after the same conjugation
--   $C=A^{-1/2}BA^{-1/2}$, midpoint convexity is reduced to
--   \[
--     \frac12 A^{-1}+\frac12 B^{-1}
--       - \left(\frac{A+B}{2}\right)^{-1}
--     =
--     A^{-1/2}\left[
--       \frac12 I+\frac12 C^{-1}-\left(\frac{I+C}{2}\right)^{-1}
--     \right]A^{-1/2}.
--   \]
--   The bracket is positive by applying the scalar arithmetic--harmonic mean inequality with
--   $a = 1$ and $c$ any eigenvalue of $C^{-1}$; continuity upgrades midpoint convexity to
--   full convexity.
--   \emph{Lean deviation}: the formal proof uses a $2 \times 2$ block-matrix positivity
--   argument and a Schur-complement calculation, rather than the scalar
--   arithmetic-harmonic-mean reduction.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Lemma 2.7. Correspondence restricted to the exponent
--   range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L279-L338
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L279-L338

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

theorem LownerHeinzCore.operatorConvexOn_one_div_Ioi :
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ 1 / x) := by sorry
