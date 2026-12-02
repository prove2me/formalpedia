-- Prove2me | Theorems.hex_c7.hex_ad.Thm_LownerHeinzCore_operatorConcaveOn_log_Ioi
-- name    : LownerHeinzCore.operatorConcaveOn_log_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:48.22021+00:00
-- url     : https://prove2.me/theorems/c7ad4431-a1b5-5ab0-9202-8d0edbbb953a
-- title:
--   Lowner Heinz Core: operator Concave On log Ioi
-- statement:
--   Logarithm operator concavity
--   (Carlen 2010, Theorem 2.6, final clause; proof using the first limit in formula (2.8))
--
--   The function
--   $f(t)=\log(t)$ is operator concave on $(0,\infty)$.
--   \emph{Lean deviation}: stated as $x \mapsto \log x$ operator concave on
--   $(0,\infty)$ in the sense of `OperatorConcaveOn`, over a fixed unital
--   $C^*$-algebra rather than matrices.
--
--   Proof: Fix self-adjoint $A,B$ with spectra in $(0,\infty)$ and $0\le u\le1$.
--   The convex combination $C=(1-u)A+uB$ again has spectrum in $(0,\infty)$.  For every
--   $0<p<1$, `rpow_sub_one_scaled_operatorConcaveOn_Ioi` gives
--   \[
--     (1-u)p^{-1}(A^p-I)+u p^{-1}(B^p-I)
--       \le p^{-1}(C^p-I).
--   \]
--   By `tendsto_cfcR_rpow_sub_one_log`, the three normalized power terms converge through
--   continuous functional calculus to $\log(A)$, $\log(B)$, and $\log(C)$ as
--   $p\downarrow0$.  The order relation is closed under such limits, hence
--   \[
--     (1-u)\log(A)+u\log(B)\le \log(C),
--   \]
--   which is the defining operator-concavity inequality after unfolding
--   `OperatorConcaveOn`.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence to the logarithm result
--   using the normalized limit of powers.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean#L371-L396
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean#L371-L396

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

theorem LownerHeinzCore.operatorConcaveOn_log_Ioi :
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ Real.log x) := by sorry
