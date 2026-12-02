-- Prove2me | Theorems.hex_52.hex_74.Thm_LownerHeinzCore_operatorConvexOn_mul_log_Ioi
-- name    : LownerHeinzCore.operatorConvexOn_mul_log_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:43.502152+00:00
-- url     : https://prove2.me/theorems/5274f2b9-1495-5507-81bd-a471edc991f5
-- title:
--   Lowner Heinz Core: operator Convex On mul log Ioi
-- statement:
--   $x\log x$ operator convexity
--   (Carlen 2010, Theorem 2.6, final clause; proof using the second limit in formula (2.8))
--
--   The function
--   $f(t)=t\log(t)$ is operator convex on $(0,\infty)$.
--   \emph{Lean deviation}: stated as $x \mapsto x\log x$ operator convex on
--   $(0,\infty)$ in the sense of `OperatorConvexOn`, over a fixed unital
--   $C^*$-algebra rather than matrices.
--
--   Proof: Carlen (2010), proof of Theorem 2.6: for $p\ne 1$ with $0\le p\le 2$ consider
--   \[
--     A \mapsto (p-1)^{-1}(A^p-A).
--   \]
--   If $1<p\le 2$, then $A\mapsto A^p$ is operator convex, so subtracting the affine map
--   $A\mapsto A$ and multiplying by the positive scalar $(p-1)^{-1}$ preserves operator
--   convexity.  If $0\le p<1$, then $A\mapsto A^p$ is operator concave, hence $A\mapsto A^p-A$ is
--   operator concave, and multiplication by the negative scalar $(p-1)^{-1}$ reverses the
--   concavity inequality into operator convexity.  For each positive definite $A$, the spectral
--   theorem reduces the limiting assertion to the scalar identity
--   \[
--     \lim_{p\to 1}\frac{t^p-t}{p-1}=t\log t
--   \]
--   on the spectrum of $A$; uniformly on the spectra involved in a fixed convexity
--   comparison, continuous functional calculus permits passage to the limit.  Since
--   operator convexity inequalities are closed under such limits, the limit map
--   $A\mapsto A\log(A)$ is operator convex.
--   \emph{Lean deviation}: the local convexity node `rpow_one_add_sub_id_scaled_operatorConvexOn_Ioi`
--   formalizes the two Carlen branches for the normalized functions
--   $q^{-1}(x^{1+q}-x)$, $-1<q<1$, $q\ne0$.  The final limit passage uses the right-hand
--   subfamily $q\downarrow0$: `tendsto_cfcR_rpow_one_add_sub_id_scaled_mul_log` rewrites the CFC
--   approximant as $X\,q^{-1}(X^q-I)$ and identifies its limit with $X\log X$.
--   Applying the closedness of
--   the order relation to the convexity inequalities for these approximants yields the displayed
--   operator-convexity inequality for $x\mapsto x\log x$.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence to the logarithm result
--   using the normalized limit of powers.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean#L588-L614
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean#L588-L614

import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.operatorConvexOn_mul_log_Ioi :
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x * Real.log x) := by sorry
